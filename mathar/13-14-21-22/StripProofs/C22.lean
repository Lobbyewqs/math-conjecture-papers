import StripProofs.Certificate

/-! Exactly two four-tile meetings with 2-by-3 bricks (Mathar, equation 48). -/
namespace StripProofs

def denominator22 : List Int := cube [1,0,0,0,0,-1]
def numerator22 : List Int := shiftPoly 6 [2,0,2,2,1,-1,1,-2,0,-1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem conjecture22 : SeriesIdentity .bricks 2 denominator22 numerator22 := by
  change SeriesIdentity .bricks 2 [1,0,0,0,0,-3,0,0,0,0,3,0,0,0,0,-1] [0,0,0,0,0,0,2,0,2,2,1,-1,1,-2,0,-1]
  apply certify .bricks 2 16 _ _ (by decide) (by decide)
  · decide
  · intro s
    cases s <;> decide

theorem conjecture22_unique : UniqueExpansion .bricks 2 denominator22 numerator22 :=
  conjecture22.uniqueExpansion (by decide)

end StripProofs
