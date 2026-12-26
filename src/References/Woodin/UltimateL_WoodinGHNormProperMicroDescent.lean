import UltimateL_WoodinGHNormTapeTransport
import UltimateL_WoodinGHNormCollapseStrict

/-! Within the actual ambient ZF model, a chosen microstep of the selected
successor containing its family of all real subsets compresses to the
same natural microstep above a strictly earlier Jensen level of the
same seed. The whole target successor is constructed, not equated with
its microstep. Arbitrary finite extra formulas and parameters may be kept. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2100000

structure GhNormProperMicro (w R S α V U i X : M.Domain) (extra : List M.Domain)
    (Φ : Lr_family) (A H G C F γ V' U' X' : M.Domain) : Prop where
  carrier : M.mem A U
  transitive : M.TransitiveSet A
  fragment : GhNormRealFragment Z R S U A H G extra Φ
  collapse : GhNormFragmentCopy (M:=M) S H C F
  index_image : Rd_entry_d α γ F
  level_image : Rd_entry_d V V' F
  micro_image : Rd_entry_d X X' F
  strictly_earlier : M.mem γ α
  stage : Ja_d S γ V'
  successor : Jh_step_d V' U'
  micro : ∃ B P Q, GhNormMicroTower Z w V' U' B P Q ∧ Rd_entry_d i X' Q

theorem GhNormRealFragment.forget {R S U A H G : M.Domain} {a b : List M.Domain} {Φ Ψ : Lr_family}
    (fr : GhNormRealFragment Z R S U A H G a Φ) (objs : ∀x∈b,x∈a) (queries : ∀q∈Ψ,q∈Φ) :
    GhNormRealFragment Z R S U A H G b Ψ := ⟨fr.hull,fr.graph,fr.surjection,fr.inclusion,fr.seed,fr.center,
      fun x hx=>fr.keep x (objs x hx),fr.extensional,fun q h=>fr.queries q (queries q h)⟩

include Z in
theorem gh_norm_native_micro_descent {w R f g S α V U FS P B W Q i X : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ss : M.TransitiveSet S)
    (stage : Ja_d S α V) (step : Jh_step_d V U) (nz : ∃ j, M.mem j α) (rs : M.mem R S)
    (su : M.mem S U) (αu : M.mem α U) (fsu : M.mem FS U) (fs : GhNormPartialNames (M:=M) R S FS)
    (pu : M.mem P U) (power : ∀ Y, M.mem Y P ↔ M.mem Y U ∧ M.MemberSubset Y R)
    (tower : GhNormMicroTower Z w V U B W Q) (ix : Rd_entry_d i X Q) (px : M.mem P X)
    (extra : List M.Domain) (inside : ∀z∈extra,M.mem z U) (Φ : Lr_family) :
    ∃ A H G C F γ V' U' X', GhNormProperMicro Z w R S α V U i X extra Φ A H G C F γ V' U' X' := by
  have tv := ja_transitive_l S K₁ ss stage.2
  have rudV := gh_flat_closed_stage Z stage nz
  have rv := ja_seed_l S K₁ stage.2 R rs
  obtain ⟨rud,sub,vu⟩ := jh_step_spec_l K₁ step
  have ru := sub R rv
  obtain ⟨_,_,wv,_⟩ := gh_rud_closed_real_core Z real rudV rv
  have wu := sub w wv
  have ws : M.MemberSubset w S := by
    obtain ⟨r,rr⟩ := baire_nonempty_l J Z real
    intro k kw
    obtain ⟨a,_,p,kp,pr⟩ := ((real.2 r).mp rr).2.2 k kw
    exact (kp.mem_l M ss (ss r (ss R rs r rr) p pr)).1
  obtain ⟨e,ee,ew⟩ := real.1.1.1
  have iw := tower.function.input_mem_of_pairMember ix
  obtain ⟨n,si,nw⟩ := real.1.1.2 i iw
  obtain ⟨L,lu,lev⟩ := gh_norm_jensen_condensation_tape Z real.1 ss stage step rudV (tv w wv)
  obtain ⟨D,Q₀,du,qu,mic,restrict⟩ := gh_norm_jensen_micro_tape Z real.1 ee nw step tower
  have row := (restrict.2 i X).mpr ⟨si.predecessor_mem,ix⟩
  obtain ⟨xu,xt⟩ := tower.inside i X ix
  let par := [w,S,α,V,L,D,Q₀,X]
  have objects : ∀z∈par,M.mem z U := by
    intro z h
    simp only [par,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  obtain ⟨A,au,ta,_,inA⟩ := rd_finite_enclosed_l K rud vu tv (par++extra) (fun z h=>
    gh_norm_successor_enclosure Z tv step z ((List.mem_append.mp h).elim (objects z) (inside z)))
  let qs := ghNormTapeQueries++Φ
  obtain ⟨H,G,fr⟩ := gh_norm_native_fragment_hull Z real idx ss stage step nz rs su αu fsu fs
    au ta (inA S (List.mem_append_left _ (by simp [par]))) (par++extra) inA qs
  obtain ⟨C,F,co⟩ := fr.collapse Z ss
  have image z (h : z∈par) := co.copy.function.2.1 z (fr.keep z (List.mem_append_left _ h))
  obtain ⟨γ,_,aγ⟩ := image α (by simp [par])
  obtain ⟨V',_,vv⟩ := image V (by simp [par])
  obtain ⟨L',_,ll⟩ := image L (by simp [par])
  obtain ⟨D',_,dd⟩ := image D (by simp [par])
  obtain ⟨Q',_,qq⟩ := image Q₀ (by simp [par])
  obtain ⟨X',_,xx⟩ := image X (by simp [par])
  have inc (q) (h : q∈ghNormTapeQueries) : q∈qs := List.mem_append_left _ h
  have fw := co.subsets w (fr.keep w (List.mem_append_left _ (by simp [par]))) ws
  have new := GhNormFragmentCopy.level Z fr ta co inc real.1 fw aγ vv ll lev
  obtain ⟨newm,newrow⟩ := GhNormFragmentCopy.micro Z fr ta co inc (co.fixes e (ws e ew))
    (co.fixes n (ws n nw)) (co.fixes i (ws i iw)) vv dd qq xx mic row
  have lt := gh_norm_micro_collapse_index_strict Z real.1 ee nw ss rs fr.seed stage step ru fr.graph
    (gh_norm_partial_names_of_surjection Z fr.surjection.1 fr.surjection.2)
    co.transit co.copy aγ new xx xt pu px power tower ix newm newrow
    (fun _ _ h s=>GhNormFragmentCopy.subset_up Z fr ta co inc rs h s)
  obtain ⟨U',nxt⟩ := jh_step_exists_l K₁ V'
  obtain ⟨B',P',Q'',tower'⟩ := gh_norm_jensen_micro_tower Z real.1 (ja_transitive_l S K₁ ss new.2) nxt
  refine ⟨A,H,G,C,F,γ,V',U',X',au,ta,
    fr.forget Z (fun _ h=>List.mem_append_right _ h) (fun _ h=>List.mem_append_right _ h),
    co,aγ,vv,xx,lt,new,nxt,B',P',Q'',tower',?_⟩
  exact gh_norm_micro_tape_match Z real.1 ee nw tower' newm newrow

#print axioms gh_norm_native_micro_descent
end UltimateL.Intro.RankMarker
