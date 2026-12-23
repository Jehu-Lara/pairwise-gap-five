import Dec
open Lean Grind Check Table Walk
namespace D00
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
def T : List M := [[(0,1)]]
def tb : Fast.Tab := [(0,1,0x1)]
theorem ht : Fast.tabchk T tb = true := by decide +kernel
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
def x0_0 : Nat := 0x6800000000000000000000000000000000000001000000000001000000000001000000000001000000000000000000000000
noncomputable def r0 : List Rec := [Dec.dec x0_0]
def a0 : Nat := 0x1
theorem c0 : Fast.fall_chk tb r0 = true := by decide +kernel
theorem e0 : Nat.beq (adj r0) a0 = true := by decide +kernel
theorem g0 : Good R T a0 := by
  have h := good_adj (R := R) T r0 (Fast.fall_ok T tb ht r0 c0)
  rwa [Nat.eq_of_beq_eq_true e0] at h
def tree : Tr := (.leaf [0])
def A : Nat := 0x1
theorem eA : Nat.beq a0 A = true := by decide +kernel
theorem gA : Good R T A := by
  have h : Good R T a0 := g0
  rwa [Nat.eq_of_beq_eq_true eA] at h
theorem ok : (root T [0] tree.vs && walk T A tree) = true := by decide +kernel
theorem solved : Solved R [0] := solve T A gA tree _ ok
#print axioms solved
end D00
