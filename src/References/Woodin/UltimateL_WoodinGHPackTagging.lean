import UltimateL_WoodinGHPackStore

/-! The tags are obtained by separation in the lower level. In the larger
carrier each tag has the same predecessor rank bound as its payload. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D L P W V β f g y u l m d : M.Domain}

variable {o h k c a' r' v' i' j' : M.Domain}

variable (lb : M.IsLimitOrdinal b) (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b L)
    (tl : M.TransitiveSet L) (wl : M.mem w L) (xl : M.mem X L)
    (fl : M.mem f L) (gl : M.mem g L) (ol : M.mem o L) (dl : M.mem d L)

include Z lb tr lev tl wl xl fl gl ol dl in
set_option maxHeartbeats 1800000 in
theorem gh_pack_tags (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (ly : M.mem L Y) (tx : M.TransitiveSet X) (vx : M.mem V X)
    (rank : Vr_d Y β V) (wb : M.mem w β) (i) (iw : M.mem i w) (v) (vv : M.mem v V) :
    ∃ t, M.mem t V ∧ GhPackTag (M:=M) w X f g o d i v t := by
  let ψ : Delta0UnarySchema 7 := {
    code := closedₛ ghPackDigit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ gh_pack_digit_delta .. }
  let ρ : Env M 7 := ⟨fun k => [w,f,g,o,d,i,v].get k,fun _ => w⟩
  have params : ∀ j, M.mem (ρ.bound j) L :=
    Fin.cases wl (Fin.cases fl (Fin.cases gl (Fin.cases ol (Fin.cases dl
      (Fin.cases (tl w wl i iw) (Fin.cases (tl X xl v (tx V vx v vv)) (fun j => j.elim0)))))))
  obtain ⟨t,lt,sep⟩ := plain_jensen_limit_separation Z lb tr lev xl ψ ρ params
  have test k : M.mem k t ↔ M.mem k X ∧ GhPackDigit (M:=M) w f g o d i v k := by
    rw [sep]
    simp only [ψ,schema_eval,ghPackDigit_sat_l Z.1]
    rfl
  have vy := ty L ly V (tl X xl V vx)
  refine ⟨t,gh_pack_rank Z ty ry vy rank wb vv (ty L ly t lt) ?_,fun k kx => ?_⟩
  · intro k kt
    exact ((test k).mp kt).2.imp And.right And.left
  exact (test k).trans (and_iff_right kx)

include Z tl wl xl fl gl ol dl in
set_option maxHeartbeats 1900000 in
theorem gh_pack_store (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (ly : M.mem L Y) (vx : M.mem V X)
    (pl : M.mem P L) (prod : M.IsCartesianProduct J P w X)
    (fy : M.mem F Y) (ff : M.IsSetFunctionFromTo J F w X) :
    ∃ H, M.mem H Y ∧ ∀ t, M.mem t H ↔ M.mem t V ∧ GhPackStore (M:=M) w X f g o d F t := by
  have sub : M.MemberSubset F L := by
    intro p pf
    obtain ⟨i,y,pair⟩ := ff.1.1 p pf
    have iy : Rd_entry_d i y F := ⟨p,pair,pf⟩
    exact tl P pl p ((prod p).mpr ⟨i,ff.input_mem_of_pairMember iy,y,ff.output_mem_of_pairMember iy,pair⟩)
  obtain ⟨B,by',tb,inc,fb⟩ := rd_bounded_enclosed_l K ry ly tl fy sub
  let ψ : Delta0UnarySchema 7 := {
    code := closedₛ ghPackStore_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ gh_pack_store_delta .. }
  let ρ : Env M 7 := ⟨fun k => [w,X,f,g,o,d,F].get k,fun _ => w⟩
  have params : ∀ j, M.mem (ρ.bound j) B :=
    Fin.cases (inc w wl) (Fin.cases (inc X xl) (Fin.cases (inc f fl) (Fin.cases (inc g gl)
      (Fin.cases (inc o ol) (Fin.cases (inc d dl) (Fin.cases fb (fun j => j.elim0)))))))
  obtain ⟨H,hy,read⟩ := rd_separation_l K ry ty by' tb ψ ρ params (inc V (tl X xl V vx))
  refine ⟨H,hy,fun t => ?_⟩
  rw [read]
  simp only [ψ,schema_eval,ghPackStore_sat_l Z.1]
  rfl

#print axioms gh_pack_tags
#print axioms gh_pack_store
end UltimateL.Intro.RankMarker
