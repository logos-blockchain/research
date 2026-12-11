//! Configurations prover B refuses, at configuration time.

use core::fmt;

/// A configuration prover B refuses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConfigError {
    /// The challenge field is not one of the permitted extensions (GL³, GL⁵,
    /// KB⁵, KB⁸): `base` its base field, `degree` its degree over it.
    Extension { base: &'static str, degree: usize },
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Extension { base, degree } => write!(
                f,
                "extension of degree {degree} over {base} is not permitted (GL³, GL⁵, KB⁵, KB⁸ only)"
            ),
        }
    }
}

impl std::error::Error for ConfigError {}
