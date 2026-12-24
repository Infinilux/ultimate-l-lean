import UltimateL_WoodinGHSteelWeakProjectionGeneric

/-! Exact finite Boolean operations on fixed named trees; a common
measure degree is selected only when rebuilding weak presentations. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.HODSeat.UBScaleSource
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

structure SteelNamedPair (w P U Γ Q F T S : M.Domain) : Prop where
  pair : M.IsCartesianProduct I Q w Γ
  words : Fseq_space_d I w Q F
  pos : Tree_d F T
  neg : Tree_d F S
  signed : ∀ x, Fn0_d w w x →
    (Tp_projection_d I w w Q F S x ↔ ¬ Tp_projection_d I w w Q F T x)
  cover : Cr_force_cover_d (M:=M) P U w Q F T S

include C in
theorem SteelNamedPair.actual_signs {w P U Γ Q F T S : M.Domain}
    (hw : M.IsOmega w) (name : SteelNamedPair C w P U Γ Q F T S)
    (O : Cond_order_d M P U P) {G} (g : Generic_d M P U P G)
    (e : FullMap M (extension_l M Z P U P G))
    (ground : ∀ z, Gval_d M P U P G z (e.map z)) :
    ∀ x, Fn0_d (e.map w) (e.map w) x →
      let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
      Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map S) x ↔
        ¬ Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x := by
  let ZE := preserves_zf_l O Z g
  have om := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have dis := projection_disjoint_absolute_l C hw name.pair name.pair name.words name.words name.pos name.neg
    (fun x h => ((name.signed x (fn0_of_function_l K (h.1.elim fun _ p => p.2.2.1))).mp h.2) h.1)
    ZE e.map e.inj e.full om
  intro x fx
  exact ⟨fun neg pos => dis x ⟨pos,neg⟩,
    fun no => (name.cover.truth_l C O g e.map ground x fx).resolve_left no⟩

include C in
theorem steel_tree_union_read {w r Q F T S U : M.Domain} (hw : M.IsOmega w)
    (fs : Fseq_space_d I w Q F) (pt : Tree_d F T) (ps : Tree_d F S)
    (read : ∀ t, M.mem t U ↔ M.mem t T ∨ M.mem t S) :
    Tree_d F U ∧ ∀ x, Tp_projection_d I w r Q F U x ↔
      Tp_projection_d I w r Q F T x ∨ Tp_projection_d I w r Q F S x := by
  have sub : M.MemberSubset U F := fun t tu => ((read t).mp tu).elim (pt.1 t) (ps.1 t)
  refine ⟨⟨sub,fun p pu t tf tp =>
    (read t).mpr (((read p).mp pu).imp (fun ht => pt.2 p ht t tf tp)
      (fun hs => ps.2 p hs t tf tp))⟩,?_⟩
  intro x
  constructor
  · rintro ⟨q,qf,qb,qx⟩
    by_cases pos : Branch_d F T q
    · exact .inl ⟨q,qf,pos,qx⟩
    · refine .inr ⟨q,qf,?_,qx⟩
      intro t tf tq
      obtain ⟨s,sf,sq,nT⟩ : ∃ s, M.mem s F ∧ M.MemberSubset s q ∧ ¬ M.mem s T :=
        Classical.byContradiction (fun no => pos (fun s sf sq => Classical.byContradiction fun ns => no ⟨s,sf,sq,ns⟩))
      have sS := ((read s).mp (qb s sf sq)).resolve_left nT
      obtain ⟨n,nw,nt⟩ := (fs t).mp tf
      obtain ⟨m,mw,ms⟩ := (fs s).mp sf
      have om := hw.members_areOrdinals K m mw
      have on := hw.members_areOrdinals K n nw
      have tc := (ds_restrict_iff_l I nt qf.1).mpr tq
      have sc := (ds_restrict_iff_l I ms qf.1).mpr sq
      rcases KP.ordinal_trichotomy_l K on om with rfl | nm | mn
      · exact (tc.eq Z.1 sc).symm ▸ sS
      · exact ps.2 s sS t tf (ds_prefix_mono_l I nt ms.1 tc sc (om.transitive.memberSubset nm))
      · exact ((read t).mp (qb t tf tq)).resolve_left (fun tT =>
          nT (pt.2 t tT s sf (ds_prefix_mono_l I ms nt.1 sc tc (on.transitive.memberSubset mn))))
  · rintro (⟨q,qf,qb,qx⟩ | ⟨q,qf,qb,qx⟩)
    · exact ⟨q,qf,fun s sf sq => (read s).mpr (.inl (qb s sf sq)),qx⟩
    · exact ⟨q,qf,fun s sf sq => (read s).mpr (.inr (qb s sf sq)),qx⟩

private theorem steel_full_tree_union {B T S : M.Domain}
    (read : ∀ t, M.mem t B ↔ M.mem t T ∨ M.mem t S)
    {N : Structure.{u}} (e : FullMap M N) :
    ∀ t, N.mem t (e.map B) ↔ N.mem t (e.map T) ∨ N.mem t (e.map S) := by
  intro t
  constructor
  · intro h
    obtain ⟨s,sb,rfl⟩ := (e.full _ _).mp h
    exact ((read _).mp sb).imp e.mem.mpr e.mem.mpr
  · rintro (h | h)
    · obtain ⟨s,st,rfl⟩ := (e.full _ _).mp h
      exact e.mem.mpr ((read _).mpr (.inl st))
    · obtain ⟨s,st,rfl⟩ := (e.full _ _).mp h
      exact e.mem.mpr ((read _).mpr (.inr st))

include C in
set_option maxHeartbeats 2800000 in
theorem steel_named_pair_meet {w P U Γ Q F T S Λ Y H T₁ S₁ : M.Domain}
    (hw : M.IsOmega w) (O : Cond_order_d M P U P)
    (count : ∃ x : Nat → M.Domain, Function.Surjective x)
    (left : SteelNamedPair C w P U Γ Q F T S) (right : SteelNamedPair C w P U Λ Y H T₁ S₁) :
    ∃ Θ Q₀ F₀ A B, SteelNamedPair C w P U Θ Q₀ F₀ A B ∧
      ∀ {N : Structure.{u}} (CN : N.Models ZFC) (e : FullMap M N), ∀ x,
        (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e.map w) (e.map w)
          (e.map Q₀) (e.map F₀) (e.map A) x ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e.map w) (e.map w)
            (e.map Q) (e.map F) (e.map T) x ∧
          Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e.map w) (e.map w)
            (e.map Y) (e.map H) (e.map T₁) x) ∧
        (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e.map w) (e.map w)
          (e.map Q₀) (e.map F₀) (e.map B) x ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e.map w) (e.map w)
            (e.map Q) (e.map F) (e.map S) x ∨
          Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) (e.map w) (e.map w)
            (e.map Y) (e.map H) (e.map S₁) x) := by
  obtain ⟨D,Q₂,F₂,A₂,dq,df,dt,_,pos⟩ := tp_projection_inter_l Z hw
    left.pair right.pair left.words right.words left.pos right.pos
  obtain ⟨G,Q₃,F₃,B₀,B₁,gq,gf,b₀,b₁,_,neg⟩ := steel_old_pair_join C hw left.pair
    left.words left.neg right.pair right.words right.neg
  obtainₛ B₂,read := ⟪B₀ ∪ B₁⟫
  have bTree := (steel_tree_union_read C (r:=w) hw gf b₀ b₁ read).1
  obtain ⟨Θ,Q₀,F₀,A,B,qp,fs,aTree,bTree',_,law⟩ :=
    steel_old_pair_join C hw dq df dt gq gf bTree
  have groundPos {N : Structure.{u}} (ZN : N.Models ZF) (e : FullMap M N) x :=
    ((law ZN e x).1).trans (pos N ZN e.map e.inj e.full
      (image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZN) hw) x)
  have groundNeg {N : Structure.{u}} (CN : N.Models ZFC) (e : FullMap M N) x := by
    let ZN := ZFC.models_zf_l CN
    have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZN) hw
    have hf := image_fseq_l Z ZN e.map e.inj e.full hw hw' gf
    exact ((law ZN e x).2).trans
      (((steel_tree_union_read CN (r:=e.map w) hw' hf
        (image_tree_l e.map e.inj e.full b₀) (image_tree_l e.map e.inj e.full b₁)
        (steel_full_tree_union read e)).2 x).trans (or_congr (neg ZN e x).1 (neg ZN e x).2))
  refine ⟨Θ,Q₀,F₀,A,B,⟨qp,fs,aTree,bTree',?_,?_⟩,fun CN e x => ⟨groundPos (ZFC.models_zf_l CN) e x,groundNeg CN e x⟩⟩
  · have dm {p q : Prop} : (¬ p ∨ ¬ q) ↔ ¬ (p ∧ q) := by
      constructor
      · rintro (hp | hq) ⟨p,q⟩
        · exact hp p
        · exact hq q
      · intro no
        by_cases hp : p
        · exact .inr fun hq => no ⟨hp,hq⟩
        · exact .inl hp
    intro x fx
    exact (groundNeg C (FullMap.identity M) x).trans
      ((or_congr (left.signed x fx) (right.signed x fx)).trans
        (dm.trans (not_congr (groundPos Z (FullMap.identity M) x).symm)))
  · intro p pp pn
    obtain ⟨enum,onto⟩ := count
    let args : Fin 5 → M.Domain := fun i => [w,Q₀,F₀,A,B].get i
    obtain ⟨f,chk⟩ := Classical.axiomOfChoice (fun i =>
      (zf_check_l M Z pp (args i)).imp fun _ h => h.1)
    refine ⟨f,chk,forces_countable_l O Z enum onto cr_tree_total_m cr_tree_total_m_freeClosed
      ⟨f,fun _ => p⟩ (fun i => check_name_l M (check_range_l M Z) pp (chk i)) pp pn ?_⟩
    intro G g gp ρ val
    let CE := preserves_zfc_l O C g
    let ZE := ZFC.models_zf_l CE
    obtain ⟨e,ck,ef,ei⟩ := check_map_l O Z g gp
    let em : FullMap M (extension_l M Z P U P G) := ⟨e,ei,ef⟩
    have ground a := (gval_check_map_l O Z g gp e ck a (e a)).mpr rfl
    have same i : ρ.bound i = e (args i) := qval_unique_l (val i) (ck _ _ (chk i))
    have eq : ρ.bound = fun i => [e w,e Q₀,e F₀,e A,e B].get i :=
      funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
        (Fin.cases (same 3) (Fin.cases (same 4) (fun i => i.elim0))))))
    apply (cr_tree_total_sat_l ZE ρ).mpr
    rw [eq]
    intro x fx
    rcases left.cover.truth_l C O g e ground x fx with l | l
    · rcases right.cover.truth_l C O g e ground x fx with r | r
      · exact .inl ((groundPos ZE em x).mpr ⟨l,r⟩)
      · exact .inr ((groundNeg CE em x).mpr (.inr r))
    · exact .inr ((groundNeg CE em x).mpr (.inl l))

#print axioms steel_named_pair_meet
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
