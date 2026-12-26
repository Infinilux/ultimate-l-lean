import UltimateL_LevySolovayCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureTowerQuotientTable
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender

/-! # Descent witnesses persist from the renewed bounded stage
We move one actual row of representatives with the full stage map.
The two measure rows need not be images of one another. Their common
ground generators guarantee exactly the forward measure-one test.
This is not a claim about reals absent from the bounded stage. -/

namespace UltimateL.Sealing.LevySolovay
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal

universe u v
section Transport

variable {N : Structure.{u}} {L : Structure.{v}}
variable (ZN : N.Models ZF) (ZL : L.Models ZF) (i : FullMap N L)

include ZN ZL in
/-- Any actual ordinal descent of a bounded row maps to a genuine
descent of the corresponding high row. Only positivity of the image
of a low measure-one set is needed, not equality of the ultrafilters. -/
theorem descent_image {ω P θ A S F : N.Domain} {B : L.Domain} (hw : N.IsOmega ω)
    (positive : ∀ n U D, Rd_entry_d n U A → N.mem D U →
      ∃ V, Rd_entry_d (i.map n) V B ∧ L.mem (i.map D) V)
    (desc : Rq_desc_reps_d ω P θ A S F) :
    Rq_desc_reps_d (i.map ω) (i.map P) (i.map θ) B (i.map S) (i.map F) := by
  have ow := image_omega_kp_l i.map i.inj i.full ZN (ZF.modelsKP ZL) hw
  have entry := image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP ZN)) ZL.1
  have pull {F₀ : N.Domain} {a b : L.Domain} (edge : Rd_entry_d a b (i.map F₀)) :=
    image_entry_pull_l (ZF.modelsKP ZN) ZL.1 i.map i.inj i.full edge
  have word (A B f : N.Domain) : Fn0_d A B f ↔ Fn0_d (i.map A) (i.map B) (i.map f) :=
    rq_fn_image_l ZN ZL i.map i.inj i.full A B f
  refine ⟨(word ω S F).mp desc.function,?_,?_⟩
  · intro n f nf
    obtain ⟨n,f,old,rfl,rfl⟩ := pull nf
    obtain ⟨X,words,fn⟩ := desc.words n f old
    exact ⟨i.map X,rq_words_image_l ZN ZL i.map i.inj i.full hw ow (desc.function.bound_l old).1 words,
      (word X θ f).mp fn⟩
  · intro n m f g suc nf mg
    obtain ⟨n,f,oldNF,rfl,rfl⟩ := pull nf
    obtain ⟨m,g,oldMG,rfl,rfl⟩ := pull mg
    have succ := (image_successor_iff_l (ZF.modelsKP ZN) ZL.1 i.map i.inj i.full).mpr suc
    obtain ⟨U,D,mU,du,lower⟩ := desc.drop n m f g succ oldNF oldMG
    obtain ⟨V,mV,dv⟩ := positive m U D mU du
    refine ⟨V,i.map D,mV,dv,fun v hv => ?_⟩
    obtain ⟨v,vd,rfl⟩ := (i.full D v).mp hv
    obtain ⟨u,fu,uv,a,aθ,b,bt,ua,vb,ba⟩ := lower v vd
    exact ⟨i.map u,(word n P u).mp fu,(image_subset_iff_l i.map i.inj i.full).mpr uv,
      i.map a,i.mem.mpr aθ,i.map b,i.mem.mpr bt,(entry u a f).mp ua,(entry v b g).mp vb,i.mem.mpr ba⟩

include ZL in
/-- Internal thread completeness of the lower tower follows from the
absence of the transported ordinal descent in the high row. -/
theorem thread_complete_of_high_no_descent (CN : N.Models ZFC)
    {ω P : N.Domain} {A Pool : N.Domain} {B : L.Domain}
    (hw : N.IsOmega ω) (tower : Rq_measure_tower_d ω P Pool A)
    (positive : ∀ n U D, Rd_entry_d n U A → N.mem D U →
      ∃ V, Rd_entry_d (i.map n) V B ∧ L.mem (i.map D) V)
    (no : ∀ θ : L.Domain, L.IsOrdinal θ →
      ¬ ∃ S F, Rq_desc_reps_d (i.map ω) (i.map P) θ B S F) :
    Rq_thread_complete_d ω P A := by
  let Z₀ := ZFC.models_zf_l CN
  let J := kp_pair_l (ZF.modelsKP Z₀)
  obtain ⟨H,sp⟩ := ZF.fseq_space_exists_l J Z₀ hw P
  obtain ⟨θ,hθ⟩ := ZF.exists_hartogsNumber Z₀ J H
  have size : ¬ N.CardinalLessOrEqual J θ H :=
    fun h => KP.mem_irrefl_d (ZF.modelsKP Z₀) θ ((hθ.2 θ hθ.1).mpr h)
  apply Classical.byContradiction
  intro absent
  obtain ⟨S,F,bad⟩ := (rq_bad_tower_reps_l Z₀ CN hw sp hθ.1 size tower).mp absent
  have moved := descent_image Z₀ ZL i hw positive bad
  have card : L.IsOrdinal (i.map θ) :=
    KP.kp_ord_image_l (ZF.modelsKP Z₀) (ZF.modelsKP ZL) i.map i.inj i.full |>.mp hθ.1
  exact no (i.map θ) card ⟨i.map S,i.map F,moved⟩

end Transport

universe wv
section Generators
variable {M : Structure.{u}} {N : Structure.{v}} {L : Structure.{wv}}
variable (e : FullMap M L) (j : FullMap M N) (i : FullMap N L)

include j e i in
/-- A common old generator suffices to send all low measure-one sets
to measure-one sets in the high row, even when those low sets are new
over the ground. -/
theorem generated_positive
    (align : ∀ x, i.map (j.map x) = e.map x)
    {D U : M.Domain} {V₀ : N.Domain} {V : L.Domain}
    (basis₀ : ∀ T, N.mem T V₀ ↔ N.MemberSubset T (j.map D) ∧
      ∃ A, M.mem A U ∧ N.MemberSubset (j.map A) T)
    (basis : ∀ T, L.mem T V ↔ L.MemberSubset T (e.map D) ∧
      ∃ A, M.mem A U ∧ L.MemberSubset (e.map A) T)
    {T : N.Domain} (tv : N.mem T V₀) : L.mem (i.map T) V := by
  obtain ⟨td,A,au,aT⟩ := (basis₀ T).mp tv
  have sub {x y : N.Domain} : L.MemberSubset (i.map x) (i.map y) ↔ N.MemberSubset x y :=
    image_subset_iff_l i.map i.inj i.full
  exact (basis _).mpr ⟨align D ▸ sub.mpr td,A,au,align A ▸ sub.mpr aT⟩

end Generators

section Capture

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P S X κ μ k alphabet : M.Domain} {G : M.Domain → Prop}
variable (high : Levy Z w δ K P S) (gen : Generic_d M P S P G)
local_alias "L" => extension_l M Z P S P G
local_alias "OL" => Levy.poset Z high
local_alias "ZL" => preserves_zf_l OL Z gen
variable (e : FullMap M L) (ground : ∀ x, Gval_d M P S P G x (e.map x))

include high gen ground in
/-- The actual renewed bounded-stage tower for a fixed high-stage row
is internally thread-complete if that high-stage row has no ordinal
descent. The stage and its tower are taken from
`capture_coherent_tower`; no branch or global homogeneity witness is
assumed in the smaller model. -/
theorem capture_thread_complete_tower
    (hw : M.IsOmega w) (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ) (wκ : M.mem w κ)
    (hμ : M.mem μ κ) (size : M.IsSetInjectionFromTo I k P μ)
    {F Y : L.Domain} (fn : Fn0_d (e.map w) Y F)
    (each : ∀ n, M.mem n w → ∀ V, Rd_entry_d (e.map n) V F →
      ∃ D₀, Rq_words_d n alphabet D₀ ∧ M.MemberSubset D₀ X ∧
        FilterZF.Maximal_d (ℳ := L) (e.map D₀) V ∧
        Ed_complete_d (e.map κ) (e.map D₀) V)
    (coh : Td_coherent_tower_d (e.map alphabet) F)
    (no : ∀ θ : L.Domain, L.IsOrdinal θ →
      ¬ ∃ S G, Rq_desc_reps_d (e.map w) (e.map alphabet) θ F S G) :
    ∃ α, M.mem α δ ∧ ∃ K₀ P₀ S₀, Levy Z w α K₀ P₀ S₀ ∧
      let H := fun p => M.mem p P₀ ∧ G p
      let E₀ := extension_l M Z P₀ S₀ P₀ H
      Generic_d M P₀ S₀ P₀ H ∧
      ∃ (j : FullMap M E₀) (i : FullMap E₀ L),
        (∀ a, Gval_d M P₀ S₀ P₀ H a (j.map a)) ∧ (∀ a, i.map (j.map a) = e.map a) ∧
        ∃ Y₀ V₀, Rq_measure_tower_d (j.map w) (j.map alphabet) Y₀ V₀ ∧
          Rq_thread_complete_d (j.map w) (j.map alphabet) V₀ := by
  obtain ⟨α,αδ,K₀,P₀,S₀,low,h,j,i,jg,align,Y₀,V₀,actual,coherent,sync⟩ :=
    capture_coherent_tower C high gen e ground hw wδ reg sl hμ size fn each coh
  let C₀ := preserves_zfc_l (Levy.poset Z low) C h
  let Z₀ := preserves_zf_l (Levy.poset Z low) Z h
  let E₀ := extension_l M Z P₀ S₀ P₀ (fun p => M.mem p P₀ ∧ G p)
  have hw₀ := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP Z₀) hw
  have match_n n U (nu : Rd_entry_d n U V₀) :
      ∃ V, Rd_entry_d (i.map n) V F ∧
        (∀ D, E₀.mem D U → L.mem (i.map D) V) ∧
        ∃ A : E₀.Domain, Rq_words_d n (j.map alphabet) A ∧
          FilterZF.Maximal_d (ℳ := E₀) A U ∧ FilterZF.Cc_d (j.map w) A U := by
    obtain ⟨n₀,nw,rfl⟩ := (j.full w n).mp (actual.bound_l nu).1
    obtain ⟨V,_,nv⟩ := fn.2.1 (e.map n₀) (e.mem.mpr nw)
    obtain ⟨D₀,U₀,word,_,_,u,complete,basis₀,basis⟩ := sync n₀ U V nu nv
    exact ⟨V,(align n₀).symm ▸ nv,fun D dU => generated_positive e j i align basis₀ basis dU,
      j.map D₀,rq_words_image_l Z Z₀ j.map j.inj j.full hw hw₀ nw word,u,
      ed_countable_l (j.mem.mpr wκ) u.2.1 complete⟩
  have tower : Rq_measure_tower_d (j.map w) (j.map alphabet) Y₀ V₀ :=
    ⟨actual,coherent,fun n U nu => (match_n n U nu).elim fun _ h => h.2.2⟩
  have positive n U D (nu : Rd_entry_d n U V₀) (du : E₀.mem D U) :
      ∃ V, Rd_entry_d (i.map n) V F ∧ L.mem (i.map D) V := by
    obtain ⟨V,nV,hV,_⟩ := match_n n U nu
    exact ⟨V,nV,hV D du⟩
  have complete := thread_complete_of_high_no_descent ZL i C₀ hw₀ tower positive
    (fun θ oθ => by simpa only [align] using no θ oθ)
  exact ⟨α,αδ,K₀,P₀,S₀,low,h,j,i,jg,align,Y₀,V₀,tower,complete⟩

end Capture

#print axioms descent_image
#print axioms thread_complete_of_high_no_descent
#print axioms generated_positive
#print axioms capture_thread_complete_tower

end UltimateL.Sealing.LevySolovay
