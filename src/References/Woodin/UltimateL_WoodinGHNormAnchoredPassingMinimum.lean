import UltimateL_WoodinGHNormAnchoredPassingIndex
import UltimateL_WoodinGHNormAnchoredPassing

/-! Minimize the actual preserved partial native root in the original
model, retaining a genuine limit above omega. If the chosen successor
had its own full real powerset, genuine proper descent would give a
strictly smaller candidate. Thus it really adds a real set over its
predecessor. This is an obstruction, not a positive Suslin tree. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
set_option maxHeartbeats 2200000

theorem gh_norm_anchored_passing_minimum {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ r E γ V δ W i T C q L B',
      M.mem r R ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      (∀Y,M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R b.T E Y) ∧
      M.SuccessorOf δ γ ∧ M.mem δ β ∧ Ja_d S δ W ∧ GhNormHighIndex (M:=M) γ ∧ M.mem E V ∧
      GhNormPassingMicro Z b.w R S γ V W i T C q L r E ∧
      (∀ a, M.mem a γ → GhNormHighIndex (M:=M) a → ∀ V' W' T' C' q' L', M.mem E V' →
        ¬GhNormPassingMicro Z b.w R S a V' W' i T' C' q' L' r E) ∧
      M.mem B' W ∧ M.MemberSubset B' R ∧ ¬M.mem B' V ∧ ¬M.mem B' T := by
  obtain ⟨r,E,γ₀,V₀,δ₀,W₀,i,T₀,C₀,q₀,L₀,rr,er,goal,minE,succ0,db0,stage0,high0,ev0,m0⟩ :=
    gh_norm_anchored_passing_start Z bs dc idx xr sel
  obtain ⟨e,ee⟩ := KP.exists_empty K
  let hw := bs.reals.1
  let ss := sel.genuine.seed.transitive
  let w := b.w
  obtainₛ A, ar := ⟪a ∈ δ₀ | GhNormHighIndex(a) ∧ GhNormAnchoredPassingCode(w,e,R,S,a,i,r,E)⟫
  have v0 := (ar γ₀).mpr ⟨succ0.predecessor_mem,high0,(gh_norm_anchored_passing_code_exact Z hw ee ss).mpr ⟨V₀,W₀,T₀,C₀,q₀,L₀,ev0,m0⟩⟩
  obtain ⟨γ,ga,minimum⟩ := KP.mem_minimal_exists_d K ⟨γ₀,v0⟩
  obtain ⟨gδ,high,code⟩ := (ar γ).mp ga
  obtain ⟨V,W,T,C,q,L,ev1,m⟩ := (gh_norm_anchored_passing_code_exact Z hw ee ss).mp code
  have noEarlier a (ag : M.mem a γ) (hi : GhNormHighIndex (M:=M) a) (V' W' T' C' q' L' : M.Domain)
      (ev2 : M.mem E V') (old : GhNormPassingMicro Z w R S a V' W' i T' C' q' L' r E) : False := by
    have ad := stage0.1.transitive γ gδ a ag
    exact minimum a ((ar a).mpr ⟨ad,hi,(gh_norm_anchored_passing_code_exact Z hw ee ss).mpr ⟨V',W',T',C',q',L',ev2,old⟩⟩) ag
  have notPower : ¬(∀ y,M.mem y C ↔ M.mem y W ∧ M.MemberSubset y R) := by
    intro power
    obtain ⟨g,V',W',T',C',q',L',lt,hi,ev2,old,_⟩ := m.descend_high_anchored Z bs idx sel rr high er ev1 power
    exact noEarlier g lt hi V' W' T' C' q' L' ev2 old
  have new : ∃ B',M.mem B' W ∧ M.MemberSubset B' R ∧ ¬M.mem B' V := by
    apply Classical.byContradiction
    intro no
    apply notPower
    apply (gh_norm_named_predecessor_power_complete_iff m.power_base).mpr
    intro y yr
    exact ⟨fun h=>Classical.byContradiction (fun nv=>no ⟨y,h,yr,nv⟩),(jh_step_spec_l P₀ m.successor).2.1 y⟩
  obtain ⟨B',bw,br,bv⟩ := new
  obtain ⟨δ,succ⟩ := KP.exists_successor K γ
  have od := KP.successor_isOrdinal K m.predecessor.1 succ
  obtain ⟨W',hw'⟩ := ja_value_exists_l S P₀ δ
  have eq := jh_step_unique_l P₀ (ja_successor_l S P₀ m.predecessor.1 succ m.predecessor.2 hw') m.successor
  have earlier : Ja_d S δ W := ⟨od,eq ▸ hw'⟩
  have δβ : M.mem δ β := by
    rcases KP.ordinal_trichotomy_l K od stage0.1 with eq'|lt|gt
    · exact eq'.symm ▸ db0
    · exact sel.genuine.level.1.transitive δ₀ db0 δ lt
    · rcases (succ δ₀).mp gt with less|same
      · exact False.elim (KP.mem_irrefl_d K δ₀ (stage0.1.transitive γ gδ δ₀ less))
      · exact False.elim (KP.mem_irrefl_d K γ ((Z.1.eq_of_same_members _ _ same) ▸ gδ))
  refine ⟨r,E,γ,V,δ,W,i,T,C,q,L,B',rr,er,goal,minE,succ,δβ,earlier,high,ev1,m,noEarlier,bw,br,bv,?_⟩
  intro bt
  exact bv ((m.power_base B').mp ((m.power_micro B').mpr ⟨bt,br⟩)).1

#print axioms gh_norm_anchored_passing_minimum
end UltimateL.Intro.RankMarker
