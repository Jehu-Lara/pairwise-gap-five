import Lower
open Lower Lean Grind
set_option maxRecDepth 20000
namespace L7
/-- block sizes [3, 3, 1], marginals ['43/126', '11/42', '25/63'] -/
def C : Cert := { n := 7, Ts := [73, 81, 97, 74, 82, 98, 76, 84, 100], p := [(7,43),(56,33),(64,50)], U := 126, K := 9, dd := 4, c0p := 2, c0n := 0 , qp := [(0,0,10),(1,1,10),(2,2,10),(3,3,10),(4,4,10),(5,5,10),(6,6,34),(0,1,2),(0,2,2),(1,2,2),(3,4,2),(3,5,2),(4,5,2)] , qn := [(0,3,2),(0,4,2),(0,5,2),(1,3,2),(1,4,2),(1,5,2),(2,3,2),(2,4,2),(2,5,2),(0,6,10),(1,6,10),(2,6,10),(3,6,8),(4,6,8),(5,6,8)], a := 4536, b := 3343 }
theorem hc : chk C = true := by decide +kernel
theorem h0 : rows C 0 64 = true := by decide +kernel
theorem h1 : rows C 64 64 = true := by decide +kernel
theorem all (s : Nat) (h : s < 2^C.n) : row C s = true := by
  have h : s < 128 := h
  by_cases k0 : s < 64
  · exact rows_ok C 0 64 h0 s (by omega) (by omega)
  by_cases k1 : s < 128
  · exact rows_ok C 64 64 h1 s (by omega) (by omega)
  omega
variable (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
/-- the gap for 7 elements is at least 4536/3343 -/
theorem cota : GapAtLeast R 7 4536 3343 := gap C hc all
#print axioms cota
end L7
