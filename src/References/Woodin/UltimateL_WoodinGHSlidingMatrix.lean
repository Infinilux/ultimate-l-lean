import UltimateL_WoodinGHSlidingCode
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


set_predicate GhSlidingMatrix / ghSlidingMatrix_m (w R l h G U D p i j) in M :=
  ⟪∃ r ∈ R, rd_entry0_sat_l(p,r,U) ∧ rd_entry0_sat_l(r,i,G) ∧
    ∃ x ∈ R, ∃ y ∈ R, GhFixedSplit(w,l,h,r,x,y) ∧ rd_entry0_sat_l(y,j,D)⟫

theorem gh_sliding_matrix_delta {n} (w R l h G U D p i j : Term n) :
    (ghSlidingMatrix_m w R l h G U D p i j).IsDelta0 :=
  .existsMem _ <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .conj (ghFixedSplit_delta ..) (rd_entry0_delta_l ..)

include lim tr lev real rx in
set_option maxHeartbeats 2550000 in
/-- Arbitrary ambient relations on θ, not just definable ones. First
code each desired row by a real, then weakly cover the row choices.
This avoids computing any ordinal pairing function inside X. -/
theorem gh_sliding_matrix
    (ad : AD_d J) (ord : M.IsOrdinal θ) (ox : M.mem θ X) (fx : M.mem F X)
    (fn : ∀ x i j, Rd_entry_d x i F → Rd_entry_d x j F → i = j)
    (surj : ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F)
    (E : M.Domain) :
    ∃ H, M.mem H X ∧ ∀ i j,
      Rd_entry_d i j H ↔ M.mem i θ ∧ M.mem j θ ∧ Rd_entry_d i j E := by
  obtain ⟨D,dx,decode⟩ := gh_sliding_code Z lim tr lev real rx ad ord ox fx fn surj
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
  obtainₛ A,test := ⟪r ∈ R | ∃ i ∈ θ, rd_entry0_sat_l(r,i,G) ∧
    ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,r,x,y) ∧
      ∀ j ∈ θ, rd_entry0_sat_l(i,j,E) ↔ rd_entry0_sat_l(y,j,D)⟫
  have hit i (it : M.mem i θ) : ∃ r, M.mem r R ∧ M.mem r A ∧ Rd_entry_d r i G := by
    obtain ⟨x,xr,xi⟩ := surj i it
    obtainₛ B,bits := ⟪j ∈ θ | rd_entry0_sat_l(i,j,E)⟫
    obtain ⟨y,yr,row⟩ := decode B
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr yr
    have ri := (g r i).mpr ⟨rr,it,x,xr,y,yr,h,xi⟩
    exact ⟨r,rr,(test r).mpr ⟨rr,i,it,ri,x,xr,y,yr,h,fun j jt =>
      ((bits j).trans (and_iff_right jt)).symm.trans (row j jt)⟩,ri⟩
  obtain ⟨p,pr,safe,meets⟩ := law A hit
  have px := ja_transitive_l S P₀ tr lev.2 R rx p pr
  obtain ⟨l,h,lx,hx,clock⟩ := gh_sliding_clock Z tr lev real rx
  obtain ⟨_,_,wx,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rx
  let φ : Delta0BinarySchema 8 := {
    code := closedₛ ghSlidingMatrix_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest
    delta0 := deltaₛ gh_sliding_matrix_delta .. }
  let ρ : Env M 8 := ⟨fun i => [w,R,l,h,G,U,D,p].get i,fun _ => w⟩
  obtain ⟨H,mx,cut⟩ := gh_sliding_relation Z lim tr lev φ ρ ox ox
    (Fin.cases wx (Fin.cases rx (Fin.cases lx (Fin.cases hx (Fin.cases gx (Fin.cases ux (Fin.cases dx (Fin.cases px (fun i => i.elim0)))))))))
  have read i j : Rd_entry_d i j H ↔ M.mem i θ ∧ M.mem j θ ∧ GhSlidingMatrix w R l h G U D p i j := by
    rw [cut]
    simp only [schema_eval,φ,ghSlidingMatrix_sat_l Z.1]
    rfl
  refine ⟨H,mx,fun i j => (read i j).trans
    (and_congr_right fun it => and_congr_right fun jt => ?_)⟩
  constructor
  · rintro ⟨r,rr,rp,ri,x,xr,y,yr,s,bit⟩
    obtain ⟨_,v,_,rv,_,_,_,_,t,row⟩ := (test r).mp (safe r rr rp)
    obtain rfl := unique r i v ri rv
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 ((gh_fixed_split Z real clock rr xr yr).mp s) t
    exact (row j jt).mpr bit
  intro ij
  obtain ⟨r,rr,rp,ri⟩ := meets i it
  obtain ⟨_,v,_,rv,x,xr,y,yr,s,row⟩ := (test r).mp (safe r rr rp)
  obtain rfl := unique r i v ri rv
  exact ⟨r,rr,rp,ri,x,xr,y,yr,(gh_fixed_split Z real clock rr xr yr).mpr s,(row j jt).mp ij⟩

#print axioms gh_sliding_matrix
end UltimateL.Intro.RankMarker
