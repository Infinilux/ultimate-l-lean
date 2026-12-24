import UBScaleLexLeast
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1800000 in
include Z in
/-- Diagonal form of the full scale limit property, including the
inequality for each finite-prefix norm at the limiting real. -/
theorem least_prefix_limit_law {w Λ Y F T x h : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ)
    (pair : M.IsCartesianProduct I Y w Λ) (fs : Fseq_space_d I w Y F)
    (fx : Fn0_d w w x) (fh : Fn0_d w Λ h)
    (diag : ∀ n, M.mem n w → ∃ y b g,
      GhChartLeftmost Z w Y F T y b ∧ M.IsRightFunctionProjection I g b w Λ ∧
      ∀ i, M.mem i n → ∀ a v, Rd_entry_d i a x → Rd_entry_d i v h →
        Rd_entry_d i a y ∧ Rd_entry_d i v g) :
    ∃ p f, GhChartLeftmost Z w Y F T x p ∧ M.IsRightFunctionProjection I f p w Λ ∧
      ∀ n, M.mem n w → LexPrefixLE n Λ f h := by
  obtain ⟨b,bf,zip⟩ := td_zip_exists_l Z pair fx fh
  have f := fn0_function_l K bf
  obtain ⟨left,right⟩ := zip_projections Z fx fh zip
  have bt : Branch_d F T b := by
    apply (tree_branch_l I Z hw fs f).mpr
    intro n nw
    obtainₛ p,pr := ⟪b ↾ n⟫ using I
    have pf := pr.isSetFunctionFromTo f ((hw.isOrdinal K).transitive.memberSubset nw)
    obtain ⟨y,c,g,least,rg,loc⟩ := diag n nw
    have pc : M.MemberSubset p c := by
      intro d dp
      obtain ⟨i,k,cd⟩ := pf.1.1 d dp
      have ik : Rd_entry_d i k p := ⟨d,cd,dp⟩
      obtain ⟨in',ib⟩ := (pr.2 i k).mp ik
      obtain ⟨u,v,iu,iv,uv⟩ := (zip i k).mp ib
      obtain ⟨j,jv,cj,ju⟩ := (least.1.2.2.2 i u).mp (loc i in' u v iu iv).1
      obtain ⟨j',u',cj',u'v⟩ := (rg.2 i v).mp (loc i in' u v iu iv).2
      have eqj := least.1.1.1.2 i j' j cj' cj
      subst j'
      have eq : jv=v := (kpair_injective_l M ju u'v).2
      have jk := kpair_unique_l M Z.1 (eq ▸ ju) uv
      subst k
      exact cj.elim (fun e he => kpair_unique_l M Z.1 he.1 cd ▸ he.2)
    exact ⟨p,least.1.2.1 p ((fs p).mpr ⟨n,nw,pf⟩) pc,pr⟩
  obtain ⟨p,pl⟩ := gh_chart_leftmost_exists Z hw oΛ pair fs ⟨b,f,bt,left⟩
  obtain ⟨g,rg⟩ := tp_right_l I Z pair pl.1.1
  exact ⟨p,g,pl,rg,fun n nw=>leftmost_prefix_le Z hw oΛ nw pair pl ⟨f,bt,left⟩ rg right⟩
#print axioms least_prefix_limit_law
end UltimateL.HODSeat.UBScaleSource
