import UltimateL_Intro_ResidualMeet

/-!
# Tagged joins of universally Baire sets

Prefix with two distinct digits. Membership of the tagged union has the
Baire property under arbitrary continuous inverse images by applying the
two certificates to the shifted map, intersecting dense opens, and then
selecting the appropriate open piece by the initial digit.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable (Z : M.Models ZF) {w z d R A B E x y : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

def Tagged (w z d R A B E : M.Domain) : Prop :=
  ∀ x, M.mem x E ↔ M.mem x R ∧ ∃ y, M.mem y R ∧ Shift (M := M) w x y ∧
    ((Rd_entry_d z z x ∧ M.mem y A) ∨ (Rd_entry_d z d x ∧ M.mem y B))

include Z in
theorem tagged_exists (w z d R A B : M.Domain) :
    ∃ E, Tagged (M := M) w z d R A B E := by
  obtainₛ E,law := ⟪x ∈ R | ∃ y ∈ R, Shift(w,x,y) ∧
    ((Rd_entry_d(z,z,x) ∧ y ∈ A) ∨ (Rd_entry_d(z,d,x) ∧ y ∈ B))⟫ using I
  exact ⟨E,law⟩

variable (reals : Baire_d I w R) (tag : Tagged (M := M) w z d R A B E)
include reals tag

theorem Tagged.read (hx : M.mem x R) (hy : M.mem y R) (sh : Shift (M := M) w x y) :
    M.mem x E ↔ ((Rd_entry_d z z x ∧ M.mem y A) ∨ (Rd_entry_d z d x ∧ M.mem y B)) := by
  constructor
  · intro e
    obtain ⟨_,u,hu,t,h⟩ := (tag x).mp e
    exact shift_unique Z reals hu hy t sh ▸ h
  · exact fun h => (tag x).mpr ⟨hx,y,hy,sh,h⟩

set_option maxHeartbeats 700000 in
theorem Tagged.universal (hz : M.mem z w) (hd : M.mem d w)
    (ubA : UniversalBaire (M := M) w R A) (ubB : UniversalBaire (M := M) w R B) :
    UniversalBaire (M := M) w R E := by
  intro X T f top hf
  obtain ⟨g,hg,sh⟩ := shift_continuous Z reals hf
  obtain ⟨F,hF,U,hU,ua⟩ := ubA X T g top hg
  obtain ⟨G,hG,V,hV,vb⟩ := ubB X T g top hg
  obtain ⟨H,hH,both⟩ := simultaneous Z top hF hG
  obtain ⟨D,hD,dd⟩ := hf.2 z hz z hz
  obtain ⟨K,hK,kk⟩ := hf.2 z hz d hd
  obtain ⟨L,hL,ll⟩ := top.1.2.2 D hD U hU
  obtain ⟨P,hP,pp⟩ := top.1.2.2 K hK V hV
  obtain ⟨W,hW,ww⟩ := open_union Z top hL hP
  refine ⟨H,hH,W,hW,?_⟩
  intro i hi res
  obtain ⟨rF,rG⟩ := both i hi res
  have ff := fn0_function_l (ZF.modelsKP Z) hf.1
  have fg := fn0_function_l (ZF.modelsKP Z) hg.1
  obtain ⟨x,hx,ex⟩ := ff.2.2 i hi
  obtain ⟨y,hy,ey⟩ := fg.2.2 i hi
  have choose (r C : M.Domain) (er : Rd_entry_d i r C) (hr : M.mem r R)
      (fn : M.IsSetFunctionFromTo I C X R) (p : M.Domain → Prop) :
      (∃ u, M.mem u R ∧ Rd_entry_d i u C ∧ p u) ↔ p r := by
    constructor
    · rintro ⟨u,_,eu,h⟩
      exact fn.1.2 i u r eu er ▸ h
    · exact fun h => ⟨r,hr,er,h⟩
  have cx := choose x f ex hx ff
  have cy := choose y g ey hy fg
  exact (ww i hi).trans <| (or_congr
    ((ll i hi).trans (and_congr ((dd i hi).trans (cx fun r => Rd_entry_d z z r))
      ((ua i hi rF).trans (cy fun r => M.mem r A))))
    ((pp i hi).trans (and_congr ((kk i hi).trans (cx fun r => Rd_entry_d z d r))
      ((vb i hi rG).trans (cy fun r => M.mem r B))))).trans <|
        (tag.read Z reals hx hy (sh i hi x ex y ey)).symm.trans (cx fun r => M.mem r E).symm

theorem Tagged.mem {Γ : M.Domain} (good : TopGamma (M := M) w R Γ)
    (hz : M.mem z w) (hd : M.mem d w) (ha : M.mem A Γ) (hb : M.mem B Γ) : M.mem E Γ :=
  (good E).mpr ⟨fun x hx => ((tag x).mp hx).1,
    tag.universal Z reals hz hd ((good A).mp ha).2 ((good B).mp hb).2⟩

end UltimateL.Intro.Wadge
