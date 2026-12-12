//! CPU lists and pinning, shared by the harness binaries (`matrix`,
//! `profile_b`): a child process pins itself to its CPUs before rayon
//! starts, so that every thread it starts runs there.

/// The CPUs of a list such as `0-15` or `0-7,16,18-19`.
pub fn parse_cpus(list: &str) -> Option<Vec<usize>> {
    let mut cpus = Vec::new();
    for part in list.trim().split(',') {
        match part.split_once('-') {
            Some((a, b)) => cpus.extend(a.trim().parse::<usize>().ok()?..=b.trim().parse().ok()?),
            None => cpus.push(part.trim().parse().ok()?),
        }
    }
    (!cpus.is_empty()).then_some(cpus)
}

/// The list form of `cpus`.
pub fn cpus_string(cpus: &[usize]) -> String {
    cpus.iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

/// The performance cores of a hybrid CPU (`/sys/devices/cpu_core/cpus`, as
/// `lscpu` reports them), or `None` on a machine without the distinction.
pub fn performance_cores() -> Option<Vec<usize>> {
    let list = std::fs::read_to_string("/sys/devices/cpu_core/cpus").ok()?;
    parse_cpus(&list)
}

/// Pins this process (its calling thread, and every thread it starts from
/// now on) to `cpus` (`sched_setaffinity`), before rayon starts its pool.
///
/// # Errors
///
/// A CPU at or above `CPU_SETSIZE`, or the system call's error.
pub fn pin_to(cpus: &[usize]) -> Result<(), String> {
    // SAFETY: `cpu_set_t` is plain data, zeroed then filled by `CPU_SET` for
    // CPUs below `CPU_SETSIZE`; `sched_setaffinity` only reads it.
    let rc = unsafe {
        let mut set: libc::cpu_set_t = core::mem::zeroed();
        for &cpu in cpus {
            if cpu >= libc::CPU_SETSIZE as usize {
                return Err(format!("CPU {cpu} out of range"));
            }
            libc::CPU_SET(cpu, &mut set);
        }
        libc::sched_setaffinity(0, core::mem::size_of::<libc::cpu_set_t>(), &set)
    };
    if rc == 0 {
        Ok(())
    } else {
        Err(format!(
            "sched_setaffinity({}): {}",
            cpus_string(cpus),
            std::io::Error::last_os_error()
        ))
    }
}
