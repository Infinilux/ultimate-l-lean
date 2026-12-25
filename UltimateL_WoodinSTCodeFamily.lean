import UltimateL_WoodinSTJoinedProjection

/-! Automatic labelling: one injection of I × κ into κ gives the
pairwise disjoint move maps for a whole internal family I. A raw row
is simply (A, ((P,L),(B,(τ,E₀)))); the local strategies are NOT part
of the row, and no choice among them is used. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ D H C A f P L B τ E₀ E σ X G Y F Q W J₀ t a b d e j U : M.Domain}

variable {κ I₀ U₀ r i : M.Domain}

set_predicate GhSTRaw / ghSTRaw_m (r A P L B τ E₀) in M :=
  ⟪∃ b c u e, kpair0_sat_l(r,A,b) ∧ kpair0_sat_l(b,c,u) ∧
    kpair0_sat_l(c,P,L) ∧ kpair0_sat_l(u,B,e) ∧ kpair0_sat_l(e,τ,E₀)⟫

structure GhSTCodeFamily (w R θ κ I₀ E : M.Domain) : Prop where
  small : M.CardinalLessOrEqual J I₀ κ
  records : ∀ r, M.mem r I₀ → ∃ A P L B τ E₀, GhSTRaw (M:=M) r A P L B τ E₀
  localCode : ∀ {r A P L B τ E₀}, M.mem r I₀ → GhSTRaw (M:=M) r A P L B τ E₀ →
    M.MemberSubset A κ ∧ M.mem A θ ∧
    ∃ V O Runs S, GhLarsonStrongCodeOutput Z w A V O Runs S P L B τ E₀
  unionEq : ∀ x, M.mem x R →
    (M.mem x E ↔ ∃ r, M.mem r I₀ ∧ ∃ A P L B τ E₀, GhSTRaw (M:=M) r A P L B τ E₀ ∧ M.mem x E₀)

set_predicate GhSTLabel / ghSTLabel_m (κ F r A f) in M using J, Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,A,κ) ∧
    ∀ a d, rd_entry0_sat_l(a,d,f) → ∃ p, kpair0_sat_l(p,r,a) ∧ rd_entry0_sat_l(p,d,F)⟫

private set_predicate GhSTLabelled / ghSTLabelled_m (κ F r u) in M using Z, J, Z.1 :=
  ⟪∃ A b a f, kpair0_sat_l(r,A,b) ∧ kpair0_sat_l(u,a,b) ∧ kpair0_sat_l(a,A,f) ∧
    GhSTLabel(κ,F,r,A,f)⟫

theorem gh_st_raw_eq {A' P' L' B' τ' E' : M.Domain}
    (first : GhSTRaw (M:=M) r A P L B τ E₀)
    (second : GhSTRaw (M:=M) r A' P' L' B' τ' E') :
    A=A' ∧ P=P' ∧ L=L' ∧ B=B' ∧ τ=τ' ∧ E₀=E' := by
  obtain ⟨_,_,_,_,rb,bu,pl,ue,te⟩ := first
  obtain ⟨_,_,_,_,rb',bu',pl',ue',te'⟩ := second
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M rb rb'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M bu bu'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pl pl'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ue ue'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M te te'
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gh_st_label_exists (prod : M.IsCartesianProduct J U₀ I₀ κ)
    (inj : M.IsSetInjectionFromTo J F U₀ κ)
    (ri : M.mem r I₀) (sub : M.MemberSubset A κ) :
    ∃ f, GhSTLabel Z κ F r A f := by
  obtainₛ (point) f,ff,law := ⟪a ∈ A ↦ d ∈ κ |
    ∃ p, kpair0_sat_l(p,r,a) ∧ rd_entry0_sat_l(p,d,F)⟫ using J
  case value =>
    intro a aa
    obtain ⟨p,pa⟩ := J.total r a
    obtain ⟨d,dk,pd⟩ := inj.1.2.2 p ((prod p).mpr ⟨r,ri,a,sub a aa,pa⟩)
    refine ⟨d,dk,⟨p,pa,pd⟩,?_⟩
    rintro e ⟨q,qa,qe⟩
    obtain rfl := J.unique pa qa
    exact inj.1.1.2 p d e pd qe
  exact ⟨f,ff,fun a d ad => ((law a d).mp ad).2⟩

theorem gh_st_label_unique {g : M.Domain}
    (inj : M.IsSetInjectionFromTo J F U₀ κ)
    (p : GhSTLabel Z κ F r A f) (q : GhSTLabel Z κ F r A g) : f=g := by
  apply (fn0_of_function_l K p.1).ext_l Z.1 (fn0_of_function_l K q.1)
  intro a aa
  obtain ⟨d,_,ad⟩ := p.1.2.2 a aa
  obtain ⟨e,_,ae⟩ := q.1.2.2 a aa
  obtain ⟨b,br,bd⟩ := p.2 a d ad
  obtain ⟨c,cr,ce⟩ := q.2 a e ae
  obtain rfl := J.unique br cr
  exact ⟨d,ad,inj.1.1.2 b e d ce bd ▸ ae⟩

theorem gh_st_label_same {A' f' r' : M.Domain}
    (inj : M.IsSetInjectionFromTo J F U₀ κ)
    (p : GhSTLabel Z κ F r A f) (q : GhSTLabel Z κ F r' A' f')
    (ad : Rd_entry_d a d f) (bd : Rd_entry_d b d f') : r=r' ∧ a=b := by
  obtain ⟨u,ur,ud⟩ := p.2 a d ad
  obtain ⟨v,vr,vd⟩ := q.2 b d bd
  obtain rfl := inj.2 u v d ud vd
  exact kpair_injective_l M ur vr

set_option maxHeartbeats 1600000 in
theorem gh_st_catalogue_graph (family : GhSTCodeFamily Z w R θ κ I₀ E)
    (prod : M.IsCartesianProduct J U₀ I₀ κ) (inj : M.IsSetInjectionFromTo J F U₀ κ) :
    ∃ C, ∀ A f P L B τ E₀, GhSTComponent (M:=M) C A f P L B τ E₀ ↔
      ∃ r, M.mem r I₀ ∧ GhSTRaw (M:=M) r A P L B τ E₀ ∧ GhSTLabel Z κ F r A f := by
  obtainₛ C,read := ⟪r ∈ I₀ ↦ u | GhSTLabelled(κ,F,r,u)⟫ using J
  case total =>
    intro r ri
    obtain ⟨A,P,L,B,τ,E₀,rec'⟩ := family.records r ri
    obtain ⟨f,lab⟩ := gh_st_label_exists Z prod inj ri (family.localCode ri rec').1
    obtain ⟨b,_,_,_,rb,_⟩ := rec'
    obtain ⟨a,af⟩ := J.total A f
    obtain ⟨u,ub⟩ := J.total a b
    exact ⟨u,A,b,a,f,rb,ub,af,lab⟩
  case unique =>
    rintro r _ u v ⟨_,_,_,_,rb,ub,af,lab⟩ ⟨_,_,_,_,rb',vb,ag,lab'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M rb rb'
    obtain rfl := gh_st_label_unique Z inj lab lab'
    obtain rfl := J.unique af ag
    exact J.unique ub vb
  refine ⟨C,?_⟩
  intro A f P L B τ E₀
  constructor
  · rintro ⟨u,uc,a,b,c,d,e,ub,af,bc,cp,bd,te⟩
    obtain ⟨r,ri,_,_,_,_,rb,ub',af',lab⟩ := (read u).mp uc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ub ub'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M af af'
    exact ⟨r,ri,⟨b,c,d,e,rb,bc,cp,bd,te⟩,lab⟩
  rintro ⟨r,ri,⟨b,c,d,e,rb,bc,cp,bd,te⟩,lab⟩
  obtain ⟨a,af⟩ := J.total A f
  obtain ⟨u,ub⟩ := J.total a b
  exact ⟨u,(read u).mpr ⟨r,ri,A,b,a,f,rb,ub,af,lab⟩,a,b,c,d,e,ub,af,bc,cp,bd,te⟩

theorem gh_st_family_catalogue (family : GhSTCodeFamily Z w R θ κ I₀ E)
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ) :
    ∃ C, GhSTCatalogue Z w R θ κ C E := by
  obtain ⟨U,prod⟩ := ZF.exists_cartesianProduct Z J I₀ κ
  obtain ⟨F,inj⟩ := ZF.infinite_product_l J Z hw inf family.small
    (ZF.exists_inclusionInjection Z J (fun _ => id)) prod
  obtain ⟨C,read⟩ := gh_st_catalogue_graph Z family prod inj
  refine ⟨C,?_,?_,?_,?_⟩
  · intro A f P L B τ E₀ part
    obtain ⟨r,_,_,lab⟩ := (read A f P L B τ E₀).mp part
    exact ⟨lab.1,fun _ _ _ ad bd => (gh_st_label_same Z inj lab lab ad bd).2⟩
  · intro A f P L B τ E₀ A' f' P' L' B' τ' E' a b d part other ad bd
    obtain ⟨r,_,rec',lab⟩ := (read A f P L B τ E₀).mp part
    obtain ⟨s,_,rec'',lab'⟩ := (read A' f' P' L' B' τ' E').mp other
    obtain ⟨rfl,_⟩ := gh_st_label_same Z inj lab lab' ad bd
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_st_raw_eq rec' rec''
    exact ⟨rfl,gh_st_label_unique Z inj lab lab',rfl,rfl,rfl,rfl,rfl⟩
  · intro A f P L B τ E₀ part
    obtain ⟨r,ri,rec',_⟩ := (read A f P L B τ E₀).mp part
    exact (family.localCode ri rec').2
  intro x xr
  rw [family.unionEq x xr]
  constructor
  · rintro ⟨r,ri,A,P,L,B,τ,E₀,rec',xe⟩
    obtain ⟨f,lab⟩ := gh_st_label_exists Z prod inj ri (family.localCode ri rec').1
    exact ⟨A,f,P,L,B,τ,E₀,(read A f P L B τ E₀).mpr ⟨r,ri,rec',lab⟩,xe⟩
  rintro ⟨A,f,P,L,B,τ,E₀,part,xe⟩
  obtain ⟨r,ri,rec',_⟩ := (read A f P L B τ E₀).mp part
  exact ⟨r,ri,A,P,L,B,τ,E₀,rec',xe⟩

theorem gh_st_family_projection (real : Baire_d J w R) (dc : Dc_d J w)
    (det : GhOrdinalDeterminacy Z w R θ)
    (inf : M.IsInfiniteCardinal J w κ) (lt : M.mem κ θ)
    (family : GhSTCodeFamily Z w R θ κ I₀ E) : GhOrdinaryProjection Z w κ E := by
  obtain ⟨C,cat⟩ := gh_st_family_catalogue Z family real.1 inf
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨_,ff,_⟩ := inf.2
  obtain ⟨p,pk,_⟩ := ff.2.2 z zw
  exact gh_st_join_projection Z cat real dc det inf.1.1 lt ⟨p,pk⟩ inf (fun _ => id)

#print axioms gh_st_catalogue_graph
#print axioms gh_st_family_catalogue
#print axioms gh_st_family_projection
end UltimateL.Intro.RankMarker
