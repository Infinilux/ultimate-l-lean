import UltimateL_WoodinGHSlidingInterpreter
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


variable (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β X)
    (real : Baire_d J w R) (rx : M.mem R X)


include lim tr lev real rx in
theorem gh_sliding_decoder (ux : M.mem U X) {a : M.Domain} (ar : M.mem a R) :
    ∃ V, M.mem V X ∧ ∀ p x, Rd_entry_d p x V ↔
      M.mem p R ∧ M.mem x R ∧
      GhChoiceRow Z w R U p x a := by
  obtain ⟨l,h,lx,hx,clock⟩ := gh_sliding_clock Z tr lev real rx
  obtain ⟨_,_,wx,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rx
  have ax := ja_transitive_l S P₀ tr lev.2 R rx a ar
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ ghFixedDecoder_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ ghFixedDecoder_delta .. }
  let ρ : Env M 6 := ⟨fun i => [w,R,l,h,U,a].get i,fun _ => w⟩
  obtain ⟨V,vx,cut⟩ := gh_sliding_relation Z lim tr lev φ ρ rx rx
    (Fin.cases wx (Fin.cases rx (Fin.cases lx (Fin.cases hx (Fin.cases ux (Fin.cases ax (fun i => i.elim0)))))))
  have read p x : Rd_entry_d p x V ↔ M.mem p R ∧ M.mem x R ∧
      GhFixedDecoder w R l h U a p x := by
    rw [cut]
    simp only [schema_eval,φ,ghFixedDecoder_sat_l Z.1]
    rfl
  refine ⟨V,vx,fun p x => (read p x).trans (and_congr_right fun _ =>
    and_congr_right fun xr => ?_)⟩
  exact exists_congr fun _ => and_congr_right fun rr =>
    and_congr (gh_fixed_split Z real clock rr xr ar) Iff.rfl


set_predicate GhSlidingBit / ghSlidingBit_m (R V F p i) in M :=
  ⟪∃ x ∈ R, rd_entry0_sat_l(p,x,V) ∧ rd_entry0_sat_l(x,i,F)⟫

theorem gh_sliding_bit_delta {n} (R V F p i : Term n) :
    (ghSlidingBit_m R V F p i).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

include lim tr lev real rx in
set_option maxHeartbeats 2150000 in
/-- A single table in X reads every ambient subset of the ordinal
from one real, provided an actual norm is already there. -/
theorem gh_sliding_code (ad : AD_d J) (ord : M.IsOrdinal θ)
    (ox : M.mem θ X) (fx : M.mem F X)
    (fn : ∀ x i j, Rd_entry_d x i F → Rd_entry_d x j F → i = j)
    (surj : ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F) :
    ∃ D, M.mem D X ∧ ∀ S, ∃ p, M.mem p R ∧
      ∀ i, M.mem i θ → (M.mem i S ↔ Rd_entry_d p i D) := by
  obtain ⟨G,gx,g⟩ := gh_sliding_norm Z lim tr lev real rx ox fx
  have unique r i j (ri : Rd_entry_d r i G) (rj : Rd_entry_d r j G) : i = j := by
    obtain ⟨_,_,_,_,_,_,s,xi⟩ := (g r i).mp ri
    obtain ⟨_,_,_,_,_,_,t,xj⟩ := (g r j).mp rj
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s t
    exact fn _ _ _ xi xj
  have onto i (it : M.mem i θ) : ∃ r, M.mem r R ∧ Rd_entry_d r i G := by
    obtain ⟨x,xr,xi⟩ := surj i it
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr xr
    exact ⟨r,rr,(g r i).mpr ⟨rr,it,x,xr,x,xr,h,xi⟩⟩
  obtain ⟨U,ux,law⟩ := gh_sliding_moschovakis Z lim tr lev real rx ad ord ox gx unique onto
  obtain ⟨a,b,_,_,tags⟩ := gh_tags Z real
  obtain ⟨V,vx,read⟩ := gh_sliding_decoder Z lim tr lev real rx ux tags.ar
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ghSlidingBit_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ gh_sliding_bit_delta .. }
  let ρ : Env M 3 := ⟨fun i => [R,V,F].get i,fun _ => R⟩
  obtain ⟨D,dx,cut⟩ := gh_sliding_relation Z lim tr lev φ ρ rx ox
    (Fin.cases rx (Fin.cases vx (Fin.cases fx (fun i => i.elim0))))
  have dec p i (pr : M.mem p R) (it : M.mem i θ) :
      Rd_entry_d p i D ↔ ∃ x, M.mem x R ∧ Rd_entry_d p x V ∧ Rd_entry_d x i F := by
    rw [cut,and_iff_right pr,and_iff_right it]
    simp only [schema_eval,φ,ghSlidingBit_sat_l Z.1]
    rfl
  refine ⟨D,dx,fun S => ?_⟩
  let A := R
  let T := θ
  let N := F
  let w' := w
  let yes := a
  obtainₛ B,test := ⟪r ∈ A | ∃ x ∈ A, ∃ y ∈ A, GhSplit(w',r,x,y) ∧
    ∃ i ∈ T, rd_entry0_sat_l(x,i,N) ∧ (i ∈ S ↔ GhEqual(y,yes))⟫
  have hit i (it : M.mem i T) : ∃ r, M.mem r A ∧ M.mem r B ∧ Rd_entry_d r i G := by
    obtain ⟨x,xr,xi⟩ := surj i it
    have tag : ∃ y, M.mem y A ∧ (M.mem i S ↔ y = yes) := by
      by_cases h : M.mem i S
      · exact ⟨yes,tags.ar,iff_of_true h rfl⟩
      · exact ⟨b,tags.br,iff_of_false h (Ne.symm tags.ab)⟩
    obtain ⟨y,yr,bit⟩ := tag
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr yr
    exact ⟨r,rr,(test r).mpr ⟨rr,x,xr,y,yr,h,i,it,xi,bit⟩,
      (g r i).mpr ⟨rr,it,x,xr,y,yr,h,xi⟩⟩
  obtain ⟨p,pr,safe,meets⟩ := law B hit
  refine ⟨p,pr,fun i it => Iff.trans ?_ (dec p i pr it).symm⟩
  constructor
  · intro is'
    obtain ⟨r,rr,rp,ri⟩ := meets i it
    obtain ⟨_,x,xr,y,_,s,j,_,xj,bit⟩ := (test r).mp (safe r rr rp)
    obtain ⟨_,_,_,_,_,_,t,xi⟩ := (g r i).mp ri
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s t
    obtain rfl := fn _ _ _ xi xj
    have eq : y = a := bit.mp is'
    exact ⟨x,xr,(read p x).mpr ⟨pr,xr,r,rr,eq ▸ s,rp⟩,xi⟩
  · rintro ⟨x,_,px,xi⟩
    obtain ⟨_,_,r,rr,s,rp⟩ := (read p x).mp px
    obtain ⟨_,_,_,_,_,t,j,_,xj,bit⟩ := (test r).mp (safe r rr rp)
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s t
    exact (fn _ _ _ xj xi) ▸ bit.mpr rfl


#print axioms gh_sliding_decoder
#print axioms gh_sliding_code
end UltimateL.Intro.RankMarker
