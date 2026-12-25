import UltimateL_Woodin44ODNegativeQ
import UltimateL_Woodin44CaseI

/-! Case split on the exact local OD cover of the original equivalence
relation. In its failure branch the *actual* ordinal-coded Vopěnka
forcing yields a negative square, with one fixed native name query. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open UltimateL.Sealing UltimateL.Intro
set_option maxHeartbeats 1800000
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def ghCjSeedMap {p d T : M.Domain} (s : Seed (M:=M) p d T) : FullMap (relativeModel Z T) M :=
  let n := la_inner_l Z s.transitive
  ⟨Subtype.val,n.inj,n.full⟩

def GhCjNegativeGround (w R Q p : M.Domain) (φ : Formula 1 4) : Prop :=
  ∃ d, M.mem d R ∧ ∃ T, ∃ s : Seed (M:=M) p d T,
    let L := relativeModel Z T
    let W := la_model_zf_l T Z s.transitive
    let p' : L.Domain := ⟨p,s.contains_left Z⟩
    let V := GhCjH W p'
    L.Models ZFC ∧ ∃ v X I₀ S : L.Domain, v.val=w ∧ Baire_d (kp_pair_l (ZF.modelsKP W)) v X ∧
    ∃ hi : Hb_d p' I₀, GhCjCodePool W p' X I₀ ∧
      (∀ i j, Entry_d L i j S ↔ L.mem i I₀ ∧ L.mem j I₀ ∧ GhCjStronger W p' i j) ∧
      Cond_order_d L I₀ S I₀ ∧ M.CardinalLessOrEqual J I₀.val w ∧
      ∃ F : GhCjHodFrame W p' v X I₀ hi, ∃ u : V.Domain, L.mem u.val I₀ ∧ ∃ b : V.Domain,
      KPair_d V b u u ∧ ∃ ρ : Env V 4, GhCjFrameRead W (ghCjSeedMap Z s) F R Q φ ρ ∧
      Forces_d V F.J₂ F.S₂ F.J₂ (.neg φ) ρ b ∧ ∀ t : Term 4, Name_d V F.J₂ (t.eval ρ)

include Z
theorem gh_cj_caseII_negative_ground {w R p Q : M.Domain}
    (amb : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (po : ∀ i, M.mem i p → M.IsOrdinal i) (eqv : Qt_equiv_d R Q)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (rep : GhCjRepresents Z w R p Q φ)
    (notI : ¬GhCjCaseI Z R Q p) : GhCjNegativeGround Z w R Q p (ghCjPairFormula φ cl) := by
  obtain ⟨d,h⟩ := Classical.not_forall.mp notI
  obtain ⟨dR,h⟩ := Classical.not_imp.mp h
  obtain ⟨T,h⟩ := Classical.not_forall.mp h
  obtain ⟨s,h⟩ := Classical.not_forall.mp h
  obtain ⟨a,h⟩ := Classical.not_forall.mp h
  obtain ⟨aR,bad⟩ := Classical.not_imp.mp h
  let L := relativeModel Z T
  let W := la_model_zf_l T Z s.transitive
  let p' : L.Domain := ⟨p,s.contains_left Z⟩
  let e := ghCjSeedMap Z s
  have oc : ∀ α, M.IsOrdinal α → ∃ z, e.map z=α :=
    fun α oa => ⟨⟨α,la_ordinal_l T (ZF.models_kpi_l Z) s.transitive oa⟩,rfl⟩
  obtain ⟨v,X,I₀,S,real,hi,codes,edge,O,h⟩ := gh_cj_one_generic_all_points Z amb ad dc po dR s
  have shared : GhCjSharedSupply W e p' X I₀ := by
    intro q qi
    obtain ⟨H,qh,hs,hg,all⟩ := h q qi
    exact ⟨H,qh,hs,gh_cj_from_generic W hg edge,all⟩
  have vw : e.map v=w := (image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) real.1).eq_l Z.1 amb.1
  have represented : GhCjRepresents Z (e.map v) R (e.map p') Q φ := by rwa [vw]
  have real' : Baire_d J (e.map v) R := vw.symm ▸ amb
  obtain ⟨U,u,_,au,ux,_,ui,un⟩ := gh_cj_actual_bad_condition W Z e oc real real' aR cl represented bad codes
  have pp a (ap : L.mem a p') := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mpr (po _ ap)
  obtain ⟨F⟩ := gh_cj_frame_exists W hi pp real ⟨a,ux _ au⟩ codes
  obtain ⟨ρ,nm,rd⟩ := gh_cj_frame_read_with_names W Z e F oc real' cl represented
  let u' : (GhCjH W p').Domain := ⟨u,ha_trans_l hi ui⟩
  obtain ⟨b,bp⟩ := (kp_pair_l (ZF.modelsKP (ghCjWH W p'))).total u' u'
  have no := gh_cj_bad_forces_negative W Z e F real codes shared eqv rd ui un bp
  have CL := gh_cj_real_ordinal_seed_zfc Z amb.1 po (fn0_of_function_l (ZF.modelsKP Z) ((amb.2 d).mp dR)) s
  have up : M.MemberSubset (e.map X) R := by
    intro y yX
    obtain ⟨x,hx,rfl⟩ := (e.full X y).mp yX
    exact (real'.2 _).mpr (image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full ((real.2 x).mp hx))
  obtain ⟨_,_,_,_,_,small,_,_⟩ := gh_vopenka_countable_product_denses Z CL e amb ad dc up codes
  exact ⟨d,dR,T,s,CL,v,X,I₀,S,vw,real,hi,codes,edge,O,small,F,u',ui,b,bp,ρ,rd,no,nm⟩

#print axioms gh_cj_caseII_negative_ground
end UltimateL.Intro.RankMarker


