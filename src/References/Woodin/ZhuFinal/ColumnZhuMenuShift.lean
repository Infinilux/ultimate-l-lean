import ColumnZhuMenuBattle
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

include Z in
theorem vp_menu_first_shift {b : Bool} {w η H σ o d : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w η H)
    (empty : ∀ x,¬ M.mem x o) (dη : M.mem d η)
    (sf : M.IsSetFunctionFromTo J σ H η) :
    ∃ a σ₁,M.mem a η ∧ M.IsSetFunctionFromTo J σ₁ H η ∧
      (b=true → Rd_entry_d o a σ) ∧
      ∀ s v,Rd_entry_d s v σ₁ ↔ M.mem s H ∧ ∃ t,Cons_d J o a s t ∧ Rd_entry_d t v σ := by
  obtain ⟨e,ee,ew⟩ := hw.1.1
  have eq : e=o := Z.1.eq_of_same_members e o fun x=>iff_of_false (ee x) (empty x)
  subst e
  have oh := (fs o).mpr ⟨o,ew,ds_empty_fun_l J empty⟩
  cases b
  · obtain ⟨σ₁,tf,tv⟩ := gm_shift_l J Z hw empty dη fs sf
    exact ⟨d,σ₁,dη,tf,fun h=>Bool.noConfusion h,tv⟩
  · obtain ⟨a,aη,oa⟩ := sf.2.2 o oh
    obtain ⟨σ₁,tf,tv⟩ := gm_shift_l J Z hw empty aη fs sf
    exact ⟨a,σ₁,aη,tf,fun _=>oa,tv⟩

include Z in
theorem vp_menu_second_shift {b : Bool} {w η H σ σ₁ o a i : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w η H)
    (empty : ∀ x,¬ M.mem x o) (aη : M.mem a η) (iη : M.mem i η)
    (sf₁ : M.IsSetFunctionFromTo J σ₁ H η)
    (first : b=true → Rd_entry_d o a σ)
    (second : b=false → Rd_entry_d o i σ₁)
    (read₁ : ∀ s v,Rd_entry_d s v σ₁ ↔ M.mem s H ∧ ∃ t,Cons_d J o a s t ∧ Rd_entry_d t v σ) :
    ∃ σ₂,M.IsSetFunctionFromTo J σ₂ H η ∧
      (∀ s v,Rd_entry_d s v σ₂ ↔ M.mem s H ∧ ∃ t,Cons_d J o i s t ∧ Rd_entry_d t v σ₁) ∧
      ∀ f,Fn0_d w η f → Gm_follows_d J b w σ₂ f →
        ∃ q g,Fn0_d w η q ∧ Fn0_d w η g ∧ Cons_d J o i f q ∧ Cons_d J o a q g ∧
          Gm_follows_d J b w σ g := by
  obtain ⟨σ₂,tf,read₂⟩ := gm_shift_l J Z hw empty iη fs sf₁
  refine ⟨σ₂,tf,read₂,fun f ff follow=>?_⟩
  obtain ⟨q,qf,cq⟩ := cons_omega_l J Z hw empty iη (fn0_function_l K ff)
  obtain ⟨g,gf,cg⟩ := cons_omega_l J Z hw empty aη qf
  have fo : Gm_follows_d J (!(!b)) w σ₂ f := by cases b <;> exact follow
  have sq : Gm_follows_d J (!b) w σ₁ q :=
    gm_shift_follows_l J Z hw empty iη read₂ (fun eq=>second (by cases b <;> simp_all))
      (fn0_function_l K ff) qf cq fo
  exact ⟨q,g,fn0_of_function_l K qf,fn0_of_function_l K gf,cq,cg,
    gm_shift_follows_l J Z hw empty aη read₁ first qf gf cg sq⟩

include Z in
theorem vp_menu_two_cons_read {w o one a i f q g : M.Domain}
    (hw : M.IsOmega w) (empty : ∀ x,¬ M.mem x o) (ow : M.mem o w) (so : M.SuccessorOf one o)
    (cq : Cons_d J o i f q) (cg : Cons_d J o a q g) :
    Rd_entry_d o a g ∧ Rd_entry_d one i g ∧
      ∀ n m k,M.mem n w → M.SuccessorOf m n → M.SuccessorOf k m → ∀ v,
        (Rd_entry_d k v g ↔ Rd_entry_d n v f) := by
  have oq : Rd_entry_d o i q := (cq.2 o i).mpr (.inl ⟨rfl,rfl⟩)
  have og : Rd_entry_d o a g := (cg.2 o a).mpr (.inl ⟨rfl,rfl⟩)
  have ig := (Cons_d.successor_l J Z hw empty ow so cg).mpr oq
  refine ⟨og,ig,fun n m k nw sm sk v=>?_⟩
  obtain ⟨m',sm',mw'⟩ := hw.1.2 n nw
  have mw : M.mem m w := sm'.eq Z.1 sm ▸ mw'
  exact (Cons_d.successor_l J Z hw empty mw sk cg).trans (Cons_d.successor_l J Z hw empty nw sm cq)

#print axioms vp_menu_first_shift
#print axioms vp_menu_second_shift
#print axioms vp_menu_two_cons_read
end UltimateL.RouteCol

