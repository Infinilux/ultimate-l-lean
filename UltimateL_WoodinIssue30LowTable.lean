import UltimateL_WoodinIssue30OldGeneric
/-!
# A bounded G-table can be recognized inside the ambient model

One old support whose uncollapse has bounded rank suffices. It need not
itself be the tower poset of a selected stage. This avoids collecting a
family of externally selected levels.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}


set_predicate GivenTable / givenTable_m (W A T G x) in M using Z.1 :=
  ⟪∃ F ∈ W, ∀ d ∈ A, d ∈ x ↔ ∃ p ∈ T, p ∈ G ∧ rd_entry0_sat_l(d,p,F)⟫

set_predicate LowTable / lowTable_m (W π L G P H) in M using I,Z.1 :=
  ⟪∃ T ∈ W, ∃ γ ∈ L, ∃ A a D, rd_entry0_sat_l(T,A,π) ∧ rd_entry0_sat_l(γ,a,π) ∧
    v_sat_l(a,D) ∧ A ⊆ D ∧ givenTable_sat_l(W,P,T,G,H)⟫

namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)

include s in
theorem given_iff (A T : D.left.Domain) (G x : M.Domain) :
    GivenTable (M:=M) D.W A.val T.val G x ↔
      Table D.groundMap A (fun c => M.mem c.val G ∧ D.left.mem c T) x := by
  constructor
  · rintro ⟨F,fw,read⟩
    let f : D.left.Domain := ⟨F,fw⟩
    refine ⟨f,fun d hd => (read d.val hd).trans ?_⟩
    constructor
    · rintro ⟨p,pt,pg,dt⟩
      let c : D.left.Domain := ⟨p,D.ground.trans _ T.property _ pt⟩
      exact ⟨c,⟨pg,pt⟩,(link_entry s.native Z.1 D.groundMap d c f).mpr dt⟩
    · rintro ⟨c,⟨cg,ct⟩,dc⟩
      exact ⟨c.val,ct,cg,(link_entry s.native Z.1 D.groundMap d c f).mp dc⟩
  · rintro ⟨f,read⟩
    refine ⟨f.val,f.property,?_⟩
    intro d hd
    let i : D.left.Domain := ⟨d,D.ground.trans _ A.property _ hd⟩
    apply (read i hd).trans
    constructor
    · rintro ⟨c,⟨cg,ct⟩,ic⟩
      exact ⟨c.val,ct,cg,(link_entry s.native Z.1 D.groundMap i c f).mp ic⟩
    · rintro ⟨p,pt,pg,it⟩
      let c : D.left.Domain := ⟨p,D.ground.trans _ T.property _ pt⟩
      exact ⟨c,⟨pg,pt⟩,(link_entry s.native Z.1 D.groundMap i c f).mpr it⟩

theorem low_iff (q : OnStages Φ) (P : D.left.Domain) (H : M.Domain) :
    LowTable (C:=C) D.W D.P s.stages.l.val s.G P.val H ↔
      ∃ u : s.stages.Stage, Table D.groundMap P (s.lowFilter u) H := by
  constructor
  · rintro ⟨T,tw,γ,gl,A,a,B,e,f,rk,sub,tab⟩
    let t : D.left.Domain := ⟨T,tw⟩
    let g : D.left.Domain := ⟨γ,D.ground.trans _ s.stages.l.property _ gl⟩
    obtain rfl := D.ground.unique_l (s.gp t) e
    obtain rfl := D.ground.unique_l (s.gp g) f
    obtain ⟨u,gu⟩ := s.above_one (show D.left.mem g s.stages.l from gl)
    have ru := (u.actual s.ground q).2
    have lift := ZF.v_mem_l I Z rk ru ((s.ground.mem _ _).mp gu)
    refine ⟨u,Table.raise s.native D.groundMap (P:=t) ?_ ((s.given_iff P t s.G H).mp tab)⟩
    intro c
    constructor
    · rintro ⟨cg,ct⟩
      have cb := sub _ ((s.ground.mem _ _).mp ct)
      exact ⟨⟨cg,(u.contains s.ground q c ((s.selected c).mp cg)).mpr
        (v_transitive_l I ru _ lift _ cb)⟩,ct⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨u,t⟩
    obtain ⟨_,rk,all,_⟩ := (q.dense (C:=C) s.ground s.native s.stages.n u.height u.level u.Q).mp
      ⟨u.woodin,u.rank,fun _ h => (u.order.carrier _).mp h,u.order.self_dense⟩
    exact ⟨u.Q.val,u.Q.property,u.height.val,u.below,_,_,_,s.gp u.Q,s.gp u.height,rk,
      fun c hc => (all c hc).1.1,(s.given_iff P u.Q s.G H).mpr t⟩

end SmallFactor
#print axioms SmallFactor.low_iff
end UltimateL.Intro.WeakCollapse.Steel66
