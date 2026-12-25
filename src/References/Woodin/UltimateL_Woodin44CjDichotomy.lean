import UltimateL_Woodin44CaseIINegativeGround
import UltimateL_Woodin44ODFusedInjection
import UltimateL_Woodin44FusionGeneric

/-! Woodin's fixed-equivalence dichotomy, Chan–Jackson Theorem 3.2.
In Case II the actual negative square and the actual internally fused
generic family meet in the same local ground, producing an N-native
injection into the original quotient. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open UltimateL.Sealing UltimateL.Intro
set_option maxHeartbeats 1400000
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include W in
private theorem cj_ground_hits {I₀ S J₂ S₂ p : N.Domain}
    (pr : Prod_d W I₀ S I₀ S J₂ S₂)
    (edge : ∀ i j, Entry_d N i j S ↔ N.mem i I₀ ∧ N.mem j I₀ ∧ GhCjStronger W p i j)
    {A B : M.Domain}
    (hits : ∀ D, N.MemberSubset D J₂ → GhCjGlobalDense J₂ S₂ D →
      ∃ t i j, N.mem t D ∧ KPair_d N t i j ∧ M.mem (e.map i) A ∧ M.mem (e.map j) B) :
    GhCjHits W p I₀ (fun i => M.mem (e.map i) A) (fun i => M.mem (e.map i) B) := by
  intro D _ dense
  obtainₛ H,hr := ⟪t ∈ J₂ | t ∈ D⟫
  obtain ⟨t,i,j,th,tp,ia,jb⟩ := hits H (fun t th => ((hr t).mp th).1) (by
    intro v vi
    obtain ⟨k,ki,l,li,vp⟩ := (pr.pair v).mp vi
    obtain ⟨a,b,ai,bi,ak,bl,t,tp,td⟩ := dense k l ki li
    have tc := (pr.pair t).mpr ⟨a,ai,b,bi,tp⟩
    exact ⟨t,tc,(hr t).mpr ⟨tc,td⟩,(pr.pair_order_l W tc vi tp vp).mpr
      ⟨(edge _ _).mpr ⟨ai,ki,ak⟩,(edge _ _).mpr ⟨bi,li,bl⟩⟩⟩)
  exact ⟨i,j,ia,jb,t,tp,((hr t).mp th).2⟩

include Z
theorem gh_cj_caseII_quotient_injection {w R p Q q C : M.Domain}
    (amb : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (po : ∀ i, M.mem i p → M.IsOrdinal i) (eqv : Qt_equiv_d R Q)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (rep : GhCjRepresents Z w R p Q φ)
    (notI : ¬GhCjCaseI Z R Q p) (quo : Qt_map_d R Q q C) : M.CardinalLessOrEqual J R C := by
  obtain ⟨d,_,T,s,CL,v,X,I₀,S,vw,loc,hi,codes,edge,O,_,F,u,ui,b,bp,ρ,rd,neg,nm⟩ :=
    gh_cj_caseII_negative_ground Z amb ad dc po eqv cl rep notI
  let L := relativeModel Z T
  let W := la_model_zf_l T Z s.transitive
  let e := ghCjSeedMap Z s
  have real' : Baire_d J (e.map v) R := by change Baire_d J v.val R; rwa [vw]
  have xr : M.MemberSubset (e.map X) R := by
    intro y yx
    obtain ⟨a,ax,rfl⟩ := (e.full X y).mp yx
    exact (real'.2 _).mpr (image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full ((loc.2 a).mp ax))
  obtain ⟨C₀,D,pair,pow,_,_,_,small⟩ := gh_vopenka_countable_product_denses Z CL e amb ad dc xr codes
  obtain ⟨J₂,S₂,pr,O₂⟩ := product_order_l W O O
  have eq : C₀=J₂ := W.1.eq_of_same_members _ _ fun z => (pair z).trans (pr.pair z).symm
  subst C₀
  obtain ⟨fam,V,pV,famFn,each,_,hit⟩ := gh_cj_fusion_full_model Z W e amb dc ui O pr O₂ pow small
  apply gh_cj_fused_negative_injection W Z e F loc codes edge real' eqv rd bp neg nm pV famFn
    (fun x H xh => ⟨(each x H xh).1.start,(each x H xh).2⟩) _ quo
  intro x y A B xc yd ne
  exact cj_ground_hits W e pr edge (hit x y A B xc yd ne)

/-- Exact dichotomy for the *given* Q. We need the ordinary ∞-Borel read
only on its own interleaved graph, not reflection/scales/regular Θ. -/
theorem gh_cj_fixed_Q_dichotomy {w R p Q : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (po : ∀ i, M.mem i p → M.IsOrdinal i) (eqv : Qt_equiv_d R Q)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (rep : GhCjRepresents Z w R p Q φ) :
    GhProfileQuotientDichotomy Z R Q := by
  intro q C quo
  by_cases cover : GhCjCaseI Z R Q p
  · exact .inl (gh_cj_caseI_quotient_order Z real ad dc eqv quo cover)
  · exact .inr (gh_cj_caseII_quotient_injection Z real ad dc po eqv cl rep cover quo)

#print axioms gh_cj_caseII_quotient_injection
#print axioms gh_cj_fixed_Q_dichotomy
end UltimateL.Intro.RankMarker
