import UltimateL_WoodinGHNormSignedSeedNames
import UltimateL_WoodinGHNormProgramNames
import UltimateL_WoodinGHFlatTermCoverage

/-! The genuine selected successor has an infinite predecessor. For a model
natural index the true earlier Jensen-stage graph is internally finite; a
single bounded evaluator for arbitrary finite programs then names every point
of the full predecessor in the successor. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 270000
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

theorem gh_norm_finite_index_nameable {w R f g S α V U F : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ts : M.TransitiveSet S) (rs : M.mem R S) (stage : Ja_d S α V) (su : M.mem S U)
    (level : Jh_step_d V U) (aw : M.mem α w) (nz : ∃ i, M.mem i α)
    (fu : M.mem F U) (names : GhNormPartialNames (M:=M) R S F) :
    ∃ H, M.mem H U ∧ GhNormPartialNames (M:=M) R V H := by
  have tv := ja_transitive_l S K₁ ts stage.2
  obtain ⟨_,vuSub,vu⟩ := jh_step_spec_l K₁ level
  have rud := gh_flat_closed_stage Z stage nz
  have rv := ja_seed_l S K₁ stage.2 R rs
  have ru := vuSub R rv
  obtain ⟨_,_,wv,_⟩ := gh_rud_closed_real_core Z real rud rv
  have γu := vuSub α (tv w wv α aw)
  have low := real.1.transitive K α aw
  have av : M.MemberSubset α V := fun i ia=>tv w wv i (low i ia)
  obtain ⟨FS,fsu,onto,field⟩ := gh_norm_partial_names_clean Z tv level ru su fu names
  obtainₛ (point) G,gf,rows := ⟪i ∈ α ↦ y ∈ V | Relative.ja_value_sat_l(S,i,y)⟫ using J
  case value =>
    intro i ia
    obtain ⟨T,jt⟩ := ja_value_exists_l S K₁ i
    exact ⟨T,ja_mem_l S K₁ ia jt stage.2,jt,fun _ js=>ja_value_unique_l S K₁ jt js⟩
  have gv := rd_finite_seq_mem_l Z real.1 rud rv aw gf
  obtain ⟨A,range⟩ := ZF.exists_range_of_setFunction Z J gf.1 gf.2.1
  obtainₛ D,dd := ⟪S ∪ A⟫
  have gen y : M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i α ∧ Rd_entry_d i y G :=
    (dd y).trans (or_congr Iff.rfl ((range y).trans (exists_congr fun i=>
      ⟨fun iy=>⟨gf.input_mem_of_pairMember iy,iy⟩,And.right⟩)))
  have flat y : M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i α ∧ Relative.Ja_value_d S i y :=
    (gen y).trans (or_congr Iff.rfl (exists_congr fun i=>
      ⟨fun h=>(rows i y).mp h.2,fun h=>⟨h.1,(rows i y).mpr h⟩⟩))
  have closed := ja_flat_rudimentary Z stage nz flat
  exact gh_norm_program_names_full Z real idx tv level ru vu (vuSub G gv) fsu γu low av nz
    ⟨R,rv⟩ rud closed gen onto field gf.1.2

theorem gh_norm_selected_infinite_predecessor {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ α V, Ja_d S α V ∧ M.SuccessorOf β α ∧ M.MemberSubset b.w α ∧
      ∀ F, M.mem F U → ¬GhNormPartialNames (M:=M) R V F := by
  obtain ⟨α,V,stage,succ,nz,out⟩ := gh_norm_selected_predecessor_uncoded Z bs dc idx xr sel
  have level := ja_successor_l S K₁ stage.1 succ stage.2 sel.genuine.level.2
  have seed := sel.genuine.seed
  have tv := ja_transitive_l S K₁ seed.transitive stage.2
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  obtain ⟨e,ez,_⟩ := bs.reals.1.1.1
  obtain ⟨S',jz⟩ := ja_value_exists_l S K₁ e
  have zeq := ja_zero_l S K₁ ez jz
  rw [zeq] at jz
  have sv := ja_mem_l S K₁ (stage.1.empty_mem_of_nonempty K nz ez) jz stage.2
  have su := (jh_step_spec_l K₁ level).2.1 S sv
  obtain ⟨F,fu,names⟩ := gh_norm_successor_signed_seed_names Z bs.reals idx bs.finite
    sel.genuine.generatorSubset sel.genuine.downset seed tv level su
  refine ⟨α,V,stage,succ,?_,out⟩
  rcases KP.ordinal_trichotomy_l K (bs.reals.1.isOrdinal K) stage.1 with h|wa|aw
  · exact fun i hi=>h ▸ hi
  · exact stage.1.transitive b.w wa
  · obtain ⟨H,hu,hit⟩ := gh_norm_finite_index_nameable Z bs.reals idx seed.transitive rs stage su level aw nz fu names
    exact False.elim (out H hu hit)

#print axioms gh_norm_finite_index_nameable
#print axioms gh_norm_selected_infinite_predecessor
end UltimateL.Intro.RankMarker
