import YesMetaZFC.Model.SetTheory.EM.BlueprintLongQuotient
import YesMetaZFC.Model.SetTheory.EM.BlueprintTailSupport
/-! The two directions of the exact ordinal cut of the actual marked
term model.  The positive direction uses the marked blueprint, moving a
single fresh last variable past the given value.  No bound or well-order
on the space of named reals occurs. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem assigned_agrees {w B κ T G : M.Domain}
    (v : ({x // M.mem x B} ⊕ {x // M.mem x κ}) → M.Domain)
    (base : ∀ a, v (.inl a)=a.val) (t : Bp_term_m I w B κ T)
    (ord : ∀ a, a ∈ t.ord_support → v (.inr a)=a.val) {x : M.Domain}
    (val : Wt_eval_d I G bp_seed_l (St_realize_m I t) x) :
    Wt_eval_d I G v (St_realize_m I t) x := by
  induction t generalizing x with
  | gen q =>
    cases q with
    | inl a => exact val.trans (base a).symm
    | inr a => exact val.trans (ord a (List.mem_singleton.mpr rfl)).symm
  | app l n p ih =>
    obtain ⟨f,s,u,ev,seq,co,read⟩ := val
    refine ⟨f,s,u,fun i => ih i (fun a ha => ord a ?_) (ev i),seq,co,read⟩
    simp only [Wt_term_m.ord_support,List.mem_flatten,List.mem_ofFn]
    exact ⟨_,⟨i,rfl⟩,ha⟩

section Positive
variable {w κ B c X R Cw Sw T Dom G H J Δ Cf Q Sf P Tf A F : M.Domain}
    (hw : M.IsOmega w) (ok : M.IsOrdinal κ) (src : Smem_d I c X R)
    (tr : M.TransitiveSet X) (sk : Wsk_d I w c X B Cw Sw T Dom G)
    (bx : M.MemberSubset B X) (kx : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d K w κ c X B B Cf Q Sf P Tf J A F)
    (bp : Bp_set_d I w c X B B H J Δ) (ind : Mc_indiscernible_d I w c X B B H)
    (unbd : ∀ a, M.mem a κ → ∃ h, M.mem h H ∧ M.mem a h)

include hw ok src tr sk bx kx cap family bp ind unbd in
set_option maxHeartbeats 3500000 in
theorem ordinal_below_fresh_mark {b x : M.Domain} (bh : M.mem b H)
    (t : Bp_term_m I w B κ T) (th : Bp_supported_d I H t) (early : Bp_supported_d I b t)
    (val : Wt_eval_d I G bp_seed_l (St_realize_m I t) x) (xκ : M.mem x κ) : M.mem x b := by
  have fresh_case (h : M.Domain) (hh : M.mem h H) (bh' : M.mem b h) (xh : M.mem x h) : M.mem x b := by
    classical
    let b₀ : {z // M.mem z κ} := ⟨b,cap b bh⟩
    let g : Bp_term_m I w B κ T := .gen (.inr b₀)
    let v : ({z // M.mem z B} ⊕ {z // M.mem z κ}) → M.Domain :=
      Sum.elim Subtype.val (fun a => if a.val=b then h else a.val)
    have vb (a : {z // M.mem z B}) : v (.inl a)=a.val := rfl
    have earlier (a : {z // M.mem z κ}) (ha : a ∈ t.ord_support) : a.val≠b := by
      intro ab
      exact (KP.mem_irrefl_d K b) (ab ▸ early a ha)
    have on₀ (a : {z // M.mem z κ}) (ha : a ∈ t.ord_support) : v (.inr a)=a.val := by simp [v,earlier a ha]
    have on₁ : v (.inr b₀)=h := by simp [v,b₀]
    have eg (a : {z // M.mem z κ}) (ha : a ∈ g.ord_support) : a=b₀ := List.mem_singleton.mp ha
    have good a (ha : a ∈ t.ord_support ∨ a ∈ g.ord_support) : M.mem (v (.inr a)) H := by
      rcases ha with ha|ha
      · exact (on₀ a ha).symm ▸ th a ha
      · exact eg a ha ▸ on₁.symm ▸ hh
    have increasing a r (ha : a ∈ t.ord_support ∨ a ∈ g.ord_support)
        (hr : r ∈ t.ord_support ∨ r ∈ g.ord_support) (ar : M.mem a.val r.val) :
        M.mem (v (.inr a)) (v (.inr r)) := by
      rcases ha with ha|ha <;> rcases hr with hr|hr
      · simpa only [on₀ a ha,on₀ r hr] using ar
      · obtain rfl := eg r hr
        exact (on₀ a ha).symm ▸ on₁.symm ▸ (ok.mem (cap h hh)).transitive b bh' a.val (early a ha)
      · obtain rfl := eg a ha
        exact ((KP.mem_irrefl_d K b) ((ok.mem (cap b bh)).transitive r.val (early r hr) b ar)).elim
      · obtain rfl := eg a ha
        obtain rfl := eg r hr
        exact ((KP.mem_irrefl_d K b) ar).elim
    have val' := assigned_agrees Z v vb t on₀ val
    have hv : Wt_eval_d I G v (St_realize_m I g) h := on₁.symm
    have hx : M.mem x X := kx x xκ
    have HX : M.MemberSubset H X := fun a ah => kx a (cap a ah)
    have moved := bl_assigned_l Z hw ok ok src tr sk bx HX cap family bp ind true t g v vb good increasing val' hv
    have belongs : Bp_mem_d I w B κ T Δ t g := moved.mpr ((src.2 x h).mpr ⟨hx,HX h hh,xh⟩)
    have gh : Bp_supported_d I H g := fun a ha => eg a ha ▸ bh
    have read := bl_assigned_l Z hw ok ok src tr sk bx HX cap family bp ind true t g bp_seed_l
      (fun _ => rfl) (fun a p => p.elim (th a) (gh a)) (fun _ _ _ _ h => h) val
      (show Wt_eval_d I G bp_seed_l (St_realize_m I g) b from rfl)
    exact ((src.2 x b).mp (read.mp belongs)).2.2
  have bk := cap b bh
  rcases ok.compare_eq_l Z.1 bk xκ with eq|lt|done
  · obtain ⟨h,hH,xh⟩ := unbd x xκ
    exact fresh_case h hH (eq.symm ▸ xh) xh
  · obtain ⟨h,hH,xh⟩ := unbd x xκ
    exact fresh_case h hH ((ok.mem (cap h hH)).transitive x xh b lt) xh
  · exact done

include hw ok src tr sk bx kx family bp ind in
set_option maxHeartbeats 3500000 in
theorem measured_limit_ordinal_cut {U g β : M.Domain}
    (measure : Nm_measure_d κ U) (large : M.mem H U)
    (enum : M.IsSetBijectionFromTo I g κ H) (inc : M.IsIncreasingOrdinalSequence I g κ)
    (bl : M.IsLimitOrdinal β) (bk : M.mem β κ) :
    ∃ b L, Rd_entry_d β b g ∧ Bp_initial_d I g β L ∧
      ∀ x, (M.mem x b ∧ ∃ s : Bp_term_m I w B κ T,
          Bp_supported_d I H s ∧ Wt_eval_d I G bp_seed_l (St_realize_m I s) x) ↔
        (M.mem x κ ∧ ∃ t : Bp_term_m I w B κ T,
          Bp_supported_d I L t ∧ Wt_eval_d I G bp_seed_l (St_realize_m I t) x) := by
  have cap := measure.ultra.1.1 H large
  obtain ⟨b,bH,eb⟩ := enum.1.1.2.2 β bk
  obtain ⟨L,_,init,lH,_,_,_⟩ := bp_initial_exists_l I Z bl.1 (ok.transitive.memberSubset bk) enum.1.1 inc
  have ub := nm_large_unbounded_l Z ok measure.ultra measure.nonprincipal measure.complete large
  refine ⟨b,L,eb,init,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨xb,s,sH,sx⟩
    exact ⟨ok.transitive b (cap b bH) x xb,
      bp_sh30_l Z hw ok bl bk src tr kx bx sk measure large ind enum inc eb init s sH xb sx⟩
  · rintro ⟨xk,t,tl,tx⟩
    have inside : Bp_supported_d I H t := fun a ha => lH a.val (tl a ha)
    have earlier : Bp_supported_d I b t := by
      intro a ha
      obtain ⟨i,ib,ia⟩ := (init a.val).mp (tl a ha)
      exact inc.2 i (enum.1.1.input_mem_of_pairMember ia) β bk ib a.val b ia eb
    exact ⟨ordinal_below_fresh_mark Z hw ok src tr sk bx kx cap family bp ind ub bH t inside earlier tx xk,
      t,inside,tx⟩
end Positive
#print axioms measured_limit_ordinal_cut
end UltimateL.Intro.RankMarker.SteelCaseTwo

