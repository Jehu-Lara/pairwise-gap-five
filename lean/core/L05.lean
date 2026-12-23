import Lower
open Lower Lean Grind
set_option maxRecDepth 20000
namespace L5
/-- block sizes [2, 2, 1], marginals ['5/13', '7/26', '9/26'] -/
def C : Cert := { n := 5, Ts := [21, 25, 22, 26], p := [(3,10),(12,7),(16,9)], U := 26, K := 4, dd := 4, c0p := 2, c0n := 0 , qp := [(0,0,6),(1,1,6),(2,2,6),(3,3,6),(4,4,14),(0,1,2),(2,3,2)] , qn := [(0,2,2),(0,3,2),(1,2,2),(1,3,2),(0,4,6),(1,4,6),(2,4,4),(3,4,4)], a := 416, b := 311 }
theorem hc : chk C = true := by decide +kernel
theorem h0 : rows C 0 32 = true := by decide +kernel
theorem all (s : Nat) (h : s < 2^C.n) : row C s = true := by
  have h : s < 32 := h
  by_cases k0 : s < 32
  · exact rows_ok C 0 32 h0 s (by omega) (by omega)
  omega
variable (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
/-- the gap for 5 elements is at least 416/311 -/
theorem cota : GapAtLeast R 5 416 311 := gap C hc all
#print axioms cota
end L5
