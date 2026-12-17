/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
import C19.Foundation
/- Modified for C19Capacity. Only the three BPZ tables used here are retained.
   Their admissibility proofs use kernel reduction. -/
namespace ShannonBounds
open Letter
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 4000
/-- An arity-`2` table of `17` words. -/
def T2b : Letter → Finset (Fin 2 → Letter)
  | B =>
      {![A, V], ![B, B], ![D, H]}
  | N =>
      {![A, A], ![N, N]}
  | A =>
      {![A, N], ![B, D], ![D, V], ![V, H]}
  | D =>
      {![D, N], ![N, A]}
  | O =>
      ∅
  | H =>
      {![H, B], ![N, V]}
  | V =>
      {![H, A], ![N, H], ![V, D], ![V, N]}

/-- `T2b` is admissible. -/
def S2b : Subst Letter Letter.sep 2 :=
  ⟨T2b, by decide +kernel, by decide +kernel⟩
/-- An arity-`3` table of `48` words. -/
def T3c : Letter → Finset (Fin 3 → Letter)
  | .B =>
      {![.A, .B, .V], ![.A, .H, .H], ![.A, .V, .A], ![.B, .B, .B], ![.D, .A, .H], ![.D, .H, .A], ![.D, .N, .H], ![.H, .A, .A], ![.H, .A, .N], ![.H, .H, .H], ![.N, .H, .D], ![.N, .V, .A], ![.V, .A, .D], ![.V, .D, .B]}
  | .N =>
      {![.A, .A, .D], ![.A, .D, .A], ![.B, .H, .D], ![.D, .A, .B], ![.D, .B, .H], ![.H, .H, .A], ![.H, .V, .H], ![.N, .N, .N], ![.V, .A, .A], ![.V, .D, .H]}
  | .A =>
      {![.A, .B, .N], ![.A, .N, .D], ![.B, .N, .A], ![.B, .V, .V], ![.H, .D, .N], ![.N, .A, .B], ![.N, .D, .A], ![.V, .N, .V], ![.V, .V, .N]}
  | .D =>
      {![.D, .N, .N], ![.N, .D, .N], ![.N, .N, .D]}
  | .O =>
      ∅
  | .H =>
      {![.B, .H, .N], ![.H, .N, .B], ![.N, .B, .H]}
  | .V =>
      {![.A, .V, .N], ![.D, .H, .N], ![.H, .N, .A], ![.N, .A, .H], ![.N, .D, .V], ![.N, .N, .V], ![.N, .V, .N], ![.V, .N, .D], ![.V, .N, .N]}

/-- `T3c` is admissible. -/
def S3c : Subst Letter Letter.sep 3 := ⟨T3c, by decide +kernel, by decide +kernel⟩
/-- `19` words of length `3`. -/
def C3a : Finset (Fin 3 → Letter) :=
  {![A, B, V], ![A, H, N], ![A, V, H], ![B, A, B], ![B, D, D], ![B, H, A], ![B, N, B],
   ![D, A, H], ![D, D, N], ![D, N, H], ![H, B, A], ![H, H, H], ![H, V, N], ![N, B, V],
   ![N, H, N], ![N, V, H], ![V, B, D], ![V, B, N], ![V, V, A]}

/-- `C3a` is pairwise separated. -/
def K3a : Code Letter Letter.sep 3 := ⟨C3a, by decide +kernel⟩
end ShannonBounds
