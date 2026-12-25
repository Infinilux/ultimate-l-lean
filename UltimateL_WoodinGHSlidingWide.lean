import UltimateL_WoodinGHSlidingTotal
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


include Z in
set_option maxHeartbeats 2900000 in
/-- A true Jensen-level surjection from P = P(R)^U, at each height d
having an internal injection into ω × ζ. All its addresses are evaluated
by the existing finite Jensen chart, and the result belongs to U. -/
theorem gh_sliding_wide_jensen
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (pu : M.mem P U) (pow : GhSlidingPower (M:=M) R U P)
    (db : M.mem d β) (pos : ∃ t, M.mem t d) (jx : Ja_d S d X)
    (gu : M.mem G U) (fu : M.mem F U)
    (gf : M.IsSetFunctionFromTo J G d w) (ff : M.IsSetFunctionFromTo J F d ζ)
    (pair : ∀ a b k i, Rd_entry_d a k G → Rd_entry_d b k G →
      Rd_entry_d a i F → Rd_entry_d b i F → a=b) :
    ∃ JX, M.mem JX U ∧ M.IsSetFunctionFromTo J JX P X ∧ M.IsSetSurjectiveOnto J JX P X := by
  obtain ⟨⟨_,_,_,ar,seed,lev,⟨su,ready⟩,_,_,_,_,_,_,_,V,ν,W,rw,ez,cut⟩,zb,_⟩ := hard
  have tr := seed.transitive
  have trans := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev trans su ready
  have xu := ja_mem_l S P₀ db jx.2 lev.2
  have du := ((ht d).mp db).1
  have rs : M.mem R S := by
    obtain ⟨b,br,_,bs,_⟩ := seed
    exact tr b bs R ((br R).mpr (.inr rfl))
  have ru := trans S su R rs
  have rx := ja_seed_l S P₀ jx.2 R rs
  have zn := (rw.2.2.1.bound_l ez).2
  obtain ⟨H,hu,rank⟩ := gh_sliding_ranks Z real seed lev su ready pu pow rw zn cut zb
  have onto i (iz : M.mem i ζ) : ∃ y, M.mem y P ∧ Rd_entry_d y i H := by
    obtain ⟨Y,yv,yi⟩ := rw.2.2.2.1 i (rw.2.1.transitive ζ zn i iz)
    have yp := (pow Y).mpr ⟨(cut Y i yi).mpr iz,(rw.1 Y).mp yv⟩
    exact ⟨Y,yp,(rank i iz Y yp).mpr yi⟩
  have single Y i j yp iz jz yi yj := (fn0_function_l K rw.2.2.1).1.2 Y i j
    ((rank i iz Y yp).mp yi) ((rank j jz Y yp).mp yj)
  obtain ⟨FS,fsu,fs,range⟩ := gh_local_seed_surj Z real idx lim lev su ar seed
  obtain ⟨T,_,C,tu,words,_,_,_,cu,covers,unique,_⟩ :=
    gh_local_named_jensen Z real idx lim tr lev su ready ru xu du pos jx fsu fs range
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨o,ow,zo⟩ := (real.1.isLimitOrdinal K).2.2 z zw
  obtain ⟨e,ew,oe⟩ := (real.1.isLimitOrdinal K).2.2 o ow
  have ne a b (ab : M.mem a b) : a≠b := by
    rintro rfl
    exact KP.mem_irrefl_d K a ab
  obtain ⟨D,du',uniq,onto'⟩ := gh_wide_values Z real idx zw ow ew
    (ne z o zo) (ne z e (((real.1.isOrdinal K).mem ew).transitive o oe z zo))
    (ne o e oe) pow lim tr lev ru du pu gu ((ht ζ).mp zb).1 hu fu gf ff onto single
    pair xu tu cu words covers unique
  exact gh_wide_total Z lim tr lev pu xu rx du' uniq onto'

set_predicate GhWideMiss / ghWideMiss_m (X H B) in M :=
  ⟪∃ D ∈ X, rd_entry0_sat_l(B,D,H) ∧ ¬ B ∈ D⟫

theorem gh_wide_miss_delta {n} (X H B : Term n) :
    (ghWideMiss_m X H B).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.neg (.mem _ _)))

include Z in
theorem gh_sliding_wide_diagonal
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (pu : M.mem P U) (xu : M.mem X U) (hu : M.mem H U)
    (hf : M.IsSetFunctionFromTo J H P X) (onto : M.IsSetSurjectiveOnto J H P X)
    (all : ∀ D, M.mem D U → M.MemberSubset D P → M.mem D X) :
    False := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ghWideMiss_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ gh_wide_miss_delta .. }
  let ρ : Env M 2 := ⟨fun i => [X,H].get i,fun _ => P⟩
  obtain ⟨D,du,row⟩ := plain_jensen_limit_separation Z lim tr lev pu φ ρ
    (Fin.cases xu (Fin.cases hu (fun i => i.elim0)))
  have law B : M.mem B D ↔ M.mem B P ∧ GhWideMiss X H B := by
    rw [row]
    simp only [φ,schema_read,ghWideMiss_sat_l Z.1]
    rfl
  have dx := all D du (fun B bd => ((law B).mp bd).1)
  obtain ⟨B,bp,bd⟩ := onto D dx
  have no : ¬ M.mem B D := by
    intro yes
    obtain ⟨_,C,_,bc,miss⟩ := (law B).mp yes
    exact miss ((hf.1.2 B D C bd bc) ▸ yes)
  exact no ((law B).mpr ⟨bp,D,dx,bd,no⟩)

include Z in
/-- True height obstruction for the decoding frame. The complete rank
segment cannot be born at a stage that U splits into countably many
blocks of size ζ. -/
theorem gh_sliding_wide_obstruction
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (frame : GhCutFrame Z U w q x α X L)
    (wτ : M.mem w τ) (τξ : M.mem τ ξ) (ξα : M.mem ξ α)
    (db : M.mem d β) (pos : ∃ t, M.mem t d) (jd : Ja_d S d D) (xd : M.mem X D)
    (gu : M.mem G U) (fu : M.mem F U)
    (gf : M.IsSetFunctionFromTo J G d w) (ff : M.IsSetFunctionFromTo J F d ζ)
    (pair : ∀ a b k i, Rd_entry_d a k G → Rd_entry_d b k G →
      Rd_entry_d a i F → Rd_entry_d b i F → a=b) : False := by
  have hard' := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_⟩,_⟩ := hard'
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  have td := ja_transitive_l S P₀ tr jd.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rud := plain_jensen_limit_rud Z lim lev
  have frame' := frame
  obtain ⟨_,_,_,_,_,_,_,_,xu,_,_,_,_,_,vx,_⟩ := frame'
  have high : ¬ M.SuccessorOf α w := by
    intro eq
    have wa := (vx.ordinal_l xu).transitive ξ ξα τ τξ
    rcases (eq τ).mp wa with tw|same
    · exact KP.mem_irrefl_d K w ((real.1.isOrdinal K).transitive τ tw w wτ)
    obtain rfl := Z.1.eq_of_same_members τ w same
    exact KP.mem_irrefl_d K τ wτ
  obtain ⟨P,pu,pow⟩ := gh_sliding_power Z real seed lev su ready xr frame high
  obtain ⟨V,vu,vf,onto⟩ := gh_sliding_wide_jensen Z real idx hard pu pow db pos jd gu fu gf ff pair
  apply gh_sliding_wide_diagonal Z lim tr lev pu (ja_mem_l S P₀ db jd.2 lev.2) vu vf onto
  intro B bu bp
  exact td X xd B (gh_sliding_families Z real tu rud xu vx wτ τξ ξα pow bu bp)

#print axioms gh_sliding_wide_jensen
#print axioms gh_sliding_wide_obstruction
end UltimateL.Intro.RankMarker
