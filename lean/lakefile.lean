import Lake
open Lake DSL

package «tensor-geometry» where
  -- See README.md in this directory for setup instructions.

-- Pinned to the Mathlib release matching lean-toolchain (v4.15.0),
-- so that prebuilt caches are available and builds are reproducible.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.15.0"

@[default_target]
lean_lib «TensorGeometry» where
  roots := #[`TensorGeometry, `GeneralSubstitution, `YoungFlattening]
