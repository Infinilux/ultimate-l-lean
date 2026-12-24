import UltimateL_WoodinGHWoodinODUnion
import UltimateL_WoodinGHWoodinProductFrame

/-! Actual HOD codes are closed under a definable family of coded
predicates indexed by an OD set. Neither the fibres nor the family of
chosen syntax codes are required to be hereditarily OD. Also records
the basic-cylinder, negation and relative-open cases on all reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

def GhWoodinHodCode (w R S p : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ c, Hb_d p c ∧ GhWideCode Z w S c ∧ ∀ x, M.mem x R → (GhWideCodeRead Z w S c x ↔ P x)

include Z in
private theorem pow_od {p X P : M.Domain} (h : Ob_d p X) (pw : M.IsPowerSetOf P X) : Ob_d p P := by
  let φ : UnarySchema 1 := ⟨closedₛ .forallE (.iff (.mem .newest (.bound 1)) (Formula.subset .newest (.bound 2)))⟩
  let ρ : Env M 1 := ⟨fun _ => X,fun _ => p⟩
  apply ob_closed_l Z p φ ρ (fun _ => h)
  intro Y
  have view : φ.denote ρ Y ↔ M.IsPowerSetOf Y X := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_subset_iff]
    rfl
  exact view.trans ⟨fun t => Z.1.eq_of_same_members _ _ fun x => (t x).trans (pw x).symm,fun e => e.symm ▸ pw⟩

theorem gh_woodin_od_bounded_exists {p w S R I : M.Domain} (real : Baire_d J w R) (words : Fseq_space_d J w w S)
    (oi : Ob_d p I) {n : Nat} (φ : BinarySchema n) (ρ : Env M n) (pars : ∀ i, Ob_d p (ρ.bound i))
    (fibres : ∀ i,M.mem i I → GhWoodinHodCode Z w R S p (φ.denote ρ i)) :
    GhWoodinHodCode Z w R S p (fun x => ∃ i, M.mem i I ∧ φ.denote ρ i x) := by
  have ro := gh_woodin_baire_od Z real p
  obtainₛ P,pw := ⟪𝒫(R)⟫
  let ψ : UnarySchema (n+2) := ⟨closedₛ Formula.existsMem (.bound 2) (Formula.forallMem (.bound 2)
    (.iff (.mem .newest (.bound 2))
      (binary_pred_m φ (fun j => .bound ⟨j.val+5,by omega⟩) (.bound 1) .newest)))⟩
  let e := (ρ.push I).push R
  have law Y : ψ.denote e Y ↔ ∃ i, M.mem i I ∧ ∀ x,M.mem x R → (M.mem x Y ↔ φ.denote ρ i x) := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,binary_pred_sat_l]
    rfl
  have oe : ∀ i, Oa_d false p (e.bound i) :=
    Fin.cases (oa_bracket_l.mpr ro) (Fin.cases (oa_bracket_l.mpr oi) (fun i => oa_bracket_l.mpr (pars i)))
  obtain ⟨T,od,ts⟩ := oa_separation_l Z false p ψ e oe (oa_bracket_l.mpr (pow_od Z ro pw))
  have coded (Y : M.Domain) (yt : M.mem Y T) :
      ∃ c,Hb_d p c ∧ GhWideCode Z w S c ∧ ∀ x,M.mem x R → (M.mem x Y ↔ GhWideCodeRead Z w S c x) := by
    obtain ⟨i,ii,row⟩ := (law Y).mp ((ts Y).mp yt).2
    obtain ⟨c,hc,vc,reads⟩ := fibres i ii
    exact ⟨c,hc,vc,fun x xr => (row x xr).trans (reads x xr).symm⟩
  obtain ⟨d,hd,vd,rd⟩ := gh_woodin_od_union Z real words (oa_bracket_l.mp od) coded
  refine ⟨d,hd,vd,fun x xr => (rd x xr).trans ⟨?_,?_⟩⟩
  · rintro ⟨Y,yt,xy⟩
    obtain ⟨i,ii,row⟩ := (law Y).mp ((ts Y).mp yt).2
    exact ⟨i,ii,(row x xr).mp xy⟩
  · rintro ⟨i,ii,yes⟩
    let χ : UnarySchema (n+1) := ⟨φ.code⟩
    obtain ⟨Y,hy⟩ := ZF.separation_exists_d Z χ (ρ.push i) R
    have row s (sr : M.mem s R) : M.mem s Y ↔ φ.denote ρ i s := (hy s).trans (and_iff_right sr)
    exact ⟨Y,(ts Y).mpr ⟨(pw Y).mpr (fun s h => ((hy s).mp h).1),(law Y).mpr ⟨i,ii,row⟩⟩,(row x xr).mpr yes⟩

theorem gh_woodin_hod_neg {p w S R : M.Domain} (real : Baire_d J w R) (words : Fseq_space_d J w w S)
    {P : M.Domain → Prop} (coded : GhWoodinHodCode Z w R S p P) : GhWoodinHodCode Z w R S p (fun x => ¬P x) := by
  obtain ⟨c,hc,code,read⟩ := coded
  let N := hb_model_l Z p
  let V := hb_model_zf_l Z p
  let e := rowMap Z p
  obtain ⟨v,hw⟩ := ZF.exists_omega V
  have wo := image_omega_kp_l e.map e.inj e.full V K hw
  obtain rfl : e.map v=w := wo.eq_l Z.1 real.1
  let A : N.Domain := ⟨S,gh_wide_fseq_hod Z wo words p⟩
  let a : N.Domain := ⟨c,hc⟩
  have onto o (h : M.IsOrdinal o) : ∃ b,e.map b=o := ⟨⟨o,ha_ordinal_l Z false p h⟩,rfl⟩
  have ca := (gh_wide_code_absolute Z V e (S:=A) (c:=a) hw wo onto).mpr code
  obtain ⟨d,_,valid,yes⟩ := gh_wide_inner_neg_all_reals Z V e hw wo ca
  exact ⟨d.val,d.property,(gh_wide_code_absolute Z V e hw wo onto).mp valid,fun x xr => (yes x).trans (not_congr (read x xr))⟩

theorem gh_woodin_hod_cylinder {p w S R s : M.Domain} (real : Baire_d J w R) (words : Fseq_space_d J w w S)
    (ss : M.mem s S) : GhWoodinHodCode Z w R S p (fun x => M.MemberSubset s x) := by
  obtain ⟨B,O,z,L,C,fib,_,fn,_⟩ := gh_wide_fibre_exists Z real.1 words (gh_wide_fseq_hod Z real.1 words p) (gh_woodin_baire_od Z real p)
  obtain ⟨q,qb,sc⟩ := fn.2.2 s ss
  obtain ⟨_,d,_,_,hd,vd,_,test⟩ := gh_wide_label_read Z fib.1 fib.2.1 qb
  have read := ((fib.2.2.2.2.2.2 s q).mp sc).2.2
  exact ⟨d,hd,vd,fun x xr => (test x).symm.trans (read x xr)⟩

#print axioms gh_woodin_od_bounded_exists
#print axioms gh_woodin_hod_neg
#print axioms gh_woodin_hod_cylinder
end UltimateL.Intro.RankMarker
