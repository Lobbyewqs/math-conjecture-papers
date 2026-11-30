import StripProofs.Certificate

/-! Exactly six four-tile meetings with 1-by-4 bars (Mathar, equation 38). -/
namespace StripProofs

def denominator14 : List Int := mulPoly (cube [1,-1,1]) (cube [1,0,-1,-1])
def numerator14 : List Int := shiftPoly 12 [1,-1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem conjecture14 : SeriesIdentity .bars 6 denominator14 numerator14 := by
  change SeriesIdentity .bars 6 [1,-3,3,-1,0,-3,6,-3,0,0,3,-3,0,0,0,-1] [0,0,0,0,0,0,0,0,0,0,0,0,1,-1]
  apply certify .bars 6 15 _ _ (by decide) (by decide)
  · decide
  · intro s
    cases s <;> decide

theorem conjecture14_unique : UniqueExpansion .bars 6 denominator14 numerator14 :=
  conjecture14.uniqueExpansion (by decide)

end StripProofs
