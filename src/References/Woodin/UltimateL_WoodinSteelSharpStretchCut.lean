import UltimateL_WoodinSteelSharpClassCoherence
import UltimateL_WoodinSteelSharpFinitePlacement
/-! Transfer the measured SH30 cut to arbitrary ordinal stretches using only
ordered placements of finite ordinal labels. No placement acts on real
parameters or is required to preserve truth. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ B c X R Cw Sw T Dom G H J Δ Cf Q Sf P Tf A F : M.Domain}
    (hw : M.IsOmega w) (ok : M.IsOrdinal κ) (src : Smem_d I c X R)
    (tr : M.TransitiveSet X) (sk : Wsk_d I w c X B Cw Sw T Dom G)
    (bx : M.MemberSubset B X) (kx : M.MemberSubset κ X)
    (family : Mc_family_d K w κ c X B B Cf Q Sf P Tf J A F)
    (bp : Bp_set_d I w c X B B H J Δ) (ind : Mc_indiscernible_d I w c X B B H)
include hw ok src tr sk bx kx family bp ind in
set_option maxHeartbeats 4200000 in
theorem sharp_cut_by_finite_placement {α β ν U e hν L}
    (ordν : M.IsLimitOrdinal ν) (νκ : M.mem ν κ) (βa : M.mem β α)
    (measure : Nm_measure_d (M:=M) κ U) (large : M.mem H U)
    (enum : M.IsSetBijectionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ)
    (atCut : Rd_entry_d ν hν e) (early : Bp_initial_d I e ν L)
    (t : Bp_term_m I w B α T)
    (f : {i // M.mem i α} → {i // M.mem i κ})
    (atMarker : (f ⟨β,βa⟩).val=hν)
    (available : ∀ i, i ∈ t.ord_support → M.mem (f i).val H)
    (order : ∀ i j, (i∈t.ord_support ∨ i.val=β) → (j∈t.ord_support ∨ j.val=β) →
      M.mem i.val j.val → M.mem (f i).val (f j).val)
    (returnChart : ∀ q : Bp_term_m I w B κ T, Bp_supported_d I L q →
      ∃ g : {i // M.mem i κ} → {i // M.mem i α},
        (∀ a, a∈t.ord_support → g (f a)=a) ∧
        (∀ b, b∈q.ord_support → M.mem (g b).val β) ∧
        ∀ i j, (i∈q.ord_support ∨ i∈(moveTerm f t).ord_support) →
          (j∈q.ord_support ∨ j∈(moveTerm f t).ord_support) →
          M.mem i.val j.val → M.mem (g i).val (g j).val)
    (below : Bp_mem_d I w B α T Δ t (.gen (.inr ⟨β,βa⟩))) :
    ∃ u : Bp_term_m I w B α T, Bp_supported_d I β u ∧ Bp_eq_d I w B α T Δ u t := by
  let β' : {i // M.mem i α} := ⟨β,βa⟩
  let v : Bp_term_m I w B α T := .gen (.inr β')
  let t' := moveTerm f t
  let v' := moveTerm f v
  have vt (a) (ha : a∈v.ord_support) : a=β' := List.mem_singleton.mp ha
  have ts : Bp_supported_d I H t' := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((sharp_move_support f t) ▸ hb)
    exact available a ha
  have vh : M.mem hν H := enum.1.1.output_mem_of_pairMember atCut
  have vs : Bp_supported_d I H v' := by
    intro a ha
    obtain rfl : a=f β' := List.mem_singleton.mp ha
    exact atMarker.symm ▸ vh
  have ab : Bp_mem_d I w B κ T Δ t' v' := sharp_atom_forward I true t v f (fun i j hi hj =>
    order i j (hi.imp_right (fun h => congrArg Subtype.val (vt i h)))
      (hj.imp_right (fun h => congrArg Subtype.val (vt j h)))) below
  have cap := measure.ultra.1.1 H large
  have hx : M.MemberSubset H X := fun a ah => kx a (cap a ah)
  have seed (a : {i // M.mem i B} ⊕ {i // M.mem i κ}) : M.mem (bp_seed_l a) X := by
    cases a with
    | inl b => exact bx _ b.property
    | inr i => exact kx _ i.property
  obtain ⟨x,_,ev⟩ := wt_eval_total_l I K hw sk bp_seed_l seed (St_realize_m I t')
  have mark : Wt_eval_d I G bp_seed_l (St_realize_m I v') hν := atMarker.symm
  have xb := ((src.2 x hν).mp ((bl_assigned_l Z hw ok ok src tr sk bx hx cap family bp ind true t' v'
    bp_seed_l (fun _ => rfl) (fun a h => h.elim (ts a) (vs a)) (fun _ _ _ _ h => h) ev mark).mp ab)).2.2
  obtain ⟨q,ql,qx⟩ := bp_sh30_l Z hw ok ordν νκ src tr kx bx sk measure large ind enum inc atCut early t' ts xb ev
  have qh : Bp_supported_d I H q := by
    intro a ha
    obtain ⟨_,_,ex⟩ := (early a.val).mp (ql a ha)
    exact enum.1.1.output_mem_of_pairMember ex
  have eq : Bp_eq_d I w B κ T Δ q t' := (bl_assigned_l Z hw ok ok src tr sk bx hx cap family bp ind false q t'
    bp_seed_l (fun _ => rfl) (fun a h => h.elim (qh a) (ts a)) (fun _ _ _ _ h => h) qx ev).mpr rfl
  obtain ⟨g,back,gb,gi⟩ := returnChart q ql
  have collapse : moveTerm g t'=t :=
    (sharp_term_move_comp f g t).trans ((sharp_term_move_agree (g ∘ f) id t back).trans (sharp_term_move_id t))
  refine ⟨moveTerm g q,?_,collapse ▸ sharp_atom_forward I false q t' g gi eq⟩
  intro a ha
  obtain ⟨b,bh,rfl⟩ := List.mem_map.mp ((sharp_move_support g q) ▸ ha)
  exact gb b bh


include hw ok src tr sk bx kx family bp ind in
set_option maxHeartbeats 6000000 in
theorem sharp_stretch_limit_predecessor {α β U e} (oa : M.IsOrdinal α)
    (lim : M.IsLimitOrdinal β) (βa : M.mem β α) (wk : M.mem w κ)
    (measure : Nm_measure_d (M:=M) κ U) (large : M.mem H U)
    (enum : M.IsSetBijectionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ)
    (t : Bp_term_m I w B α T) (below : Bp_mem_d I w B α T Δ t (.gen (.inr ⟨β,βa⟩))) :
    ∃ u : Bp_term_m I w B α T, Bp_supported_d I β u ∧ Bp_eq_d I w B α T Δ u t := by
  have cap := measure.ultra.1.1 H large
  have ub := nm_large_unbounded_l Z ok measure.ultra measure.nonprincipal measure.complete large
  have κlim : M.IsLimitOrdinal κ := ⟨ok,⟨w,wk⟩,fun x xk => (ub x xk).elim
    (fun h hh => ⟨h,cap h hh.1,hh.2⟩)⟩
  let β' : Os M α := ⟨β,βa⟩
  let S := β'::t.ord_support
  obtain ⟨h,_,wh⟩ := enum.1.1.2.2 w wk
  obtain ⟨L,_,early,_,_,_,_⟩ := bp_initial_exists_l I Z (hw.isOrdinal K) (ok.transitive.memberSubset wk) enum.1.1 inc
  obtain ⟨f,atβ,inside,data⟩ := consecutive_cut_placement Z hw oa κlim wk βa enum.1.1 inc cap wh early t.ord_support
  have si {a : Os M α} (aT : a∈t.ord_support ∨ a.val=β) : a∈S := by
    rcases aT with h|h
    · exact List.mem_cons_of_mem _ h
    · exact (Subtype.ext h : a=β').symm ▸ List.mem_cons_self ..
  apply sharp_cut_by_finite_placement Z hw ok src tr sk bx kx family bp ind (hw.isLimitOrdinal K) wk βa measure large
    enum inc wh early t f atβ (fun a _ => inside a) (fun a b ha hb => (data.mono a b (si ha) (si hb)).mpr) _ below
  intro q ql
  obtain ⟨g,back,bd,ord⟩ := extend_finite_cut Z oa ok lim βa data q.ord_support ql
  have port a (ha : a∈q.ord_support ∨ a∈(moveTerm f t).ord_support) :
      a∈q.ord_support ∨ ∃ b, b∈S ∧ f b=a := by
    rcases ha with h|h
    · exact .inl h
    · obtain ⟨b,bt,rfl⟩ := List.mem_map.mp ((sharp_move_support f t) ▸ h)
      exact .inr ⟨b,si (.inl bt),rfl⟩
  exact ⟨g,fun a h => back a (si (.inl h)),bd,fun a b ha hb => ord a b (port a ha) (port b hb)⟩


include hw ok src tr sk bx kx family bp ind in
set_option maxHeartbeats 2200000 in
theorem sharp_stretch_cut_is_old {α β U e} (oa : M.IsOrdinal α)
    (lim : M.IsLimitOrdinal β) (βa : M.mem β α) (wk : M.mem w κ)
    (measure : Nm_measure_d (M:=M) κ U) (large : M.mem H U)
    (enum : M.IsSetBijectionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ)
    (t : Bp_term_m I w B α T) (below : Bp_mem_d I w B α T Δ t (.gen (.inr ⟨β,βa⟩))) :
    ∃ q : Bp_term_m I w B β T, Bp_eq_d I w B α T Δ
      (moveTerm (fun a : Os M β => (⟨a.val,oa.transitive _ βa a.val a.property⟩ : Os M α)) q) t := by
  classical
  let up (a : Os M β) : Os M α := ⟨a.val,oa.transitive _ βa a.val a.property⟩
  obtain ⟨a,ab⟩ := lim.2.1
  let down (b : Os M α) : Os M β := if h : M.mem b.val β then ⟨b.val,h⟩ else ⟨a,ab⟩
  obtain ⟨u,sup,eq⟩ := sharp_stretch_limit_predecessor Z hw ok src tr sk bx kx family bp ind oa
    lim βa wk measure large enum inc t below
  have cancel := (sharp_term_move_comp down up u).trans
    ((sharp_term_move_agree (up ∘ down) id u (fun b h => by
      apply Subtype.ext
      simp only [Function.comp_apply,down,dite_eq_left (sup b h),up,id_eq])).trans (sharp_term_move_id u))
  exact ⟨moveTerm down u,cancel.symm ▸ eq⟩

#print axioms sharp_stretch_cut_is_old
end UltimateL.Intro.RankMarker.SteelCaseTwo
