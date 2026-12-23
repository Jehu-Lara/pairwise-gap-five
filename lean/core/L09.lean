import Lower
open Lower Lean Grind
set_option maxRecDepth 20000
namespace L9
/-- block sizes [4, 4, 1], marginals ['101/292', '43/146', '105/292'] -/
def C : Cert := { n := 9, Ts := [273, 289, 321, 385, 274, 290, 322, 386, 276, 292, 324, 388, 280, 296, 328, 392], p := [(15,101),(240,86),(256,105)], U := 292, K := 16, dd := 4, c0p := 6, c0n := 0 , qp := [(0,0,12),(1,1,12),(2,2,12),(3,3,12),(4,4,12),(5,5,12),(6,6,12),(7,7,12),(8,8,58),(0,1,2),(0,2,2),(0,3,2),(1,2,2),(1,3,2),(2,3,2),(4,5,2),(4,6,2),(4,7,2),(5,6,2),(5,7,2),(6,7,2)] , qn := [(0,4,2),(0,5,2),(0,6,2),(0,7,2),(1,4,2),(1,5,2),(1,6,2),(1,7,2),(2,4,2),(2,5,2),(2,6,2),(2,7,2),(3,4,2),(3,5,2),(3,6,2),(3,7,2),(0,8,12),(1,8,12),(2,8,12),(3,8,12),(4,8,10),(5,8,10),(6,8,10),(7,8,10)], a := 18688, b := 13609 }
theorem hc : chk C = true := by decide +kernel
theorem h0 : rows C 0 128 = true := by decide +kernel
theorem h1 : rows C 128 128 = true := by decide +kernel
theorem h2 : rows C 256 128 = true := by decide +kernel
theorem h3 : rows C 384 128 = true := by decide +kernel
theorem all (s : Nat) (h : s < 2^C.n) : row C s = true := by
  have h : s < 512 := h
  by_cases k0 : s < 128
  · exact rows_ok C 0 128 h0 s (by omega) (by omega)
  by_cases k1 : s < 256
  · exact rows_ok C 128 128 h1 s (by omega) (by omega)
  by_cases k2 : s < 384
  · exact rows_ok C 256 128 h2 s (by omega) (by omega)
  by_cases k3 : s < 512
  · exact rows_ok C 384 128 h3 s (by omega) (by omega)
  omega
variable (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
/-- the gap for 9 elements is at least 18688/13609 -/
theorem cota : GapAtLeast R 9 18688 13609 := gap C hc all
#print axioms cota
end L9
