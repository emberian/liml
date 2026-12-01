//! The fantasy G3's hardware, the part that is pure: every device as code over an abstract
//! file system and abstract byte streams, and beside each its reference model (`oracle`),
//! the state machine design/MACHINE.md states as the device's contract.
pub mod codec;
pub mod cut;
pub mod fs;
pub mod legacy;
pub mod oracle;
