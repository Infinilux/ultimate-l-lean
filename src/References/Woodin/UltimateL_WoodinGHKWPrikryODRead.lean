import UltimateL_WoodinGHKWPrikryNoCountable

/-! Preservation with the *right* ground parameters for one internally
given family of forcing questions. The decoded bits do not use the
starting upper part or the resulting generic. They only ask whether
some positive condition with the given stem exists. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

set_predicate GhKWStemBits / ghKWStemBits_m (E I H s B) in M using Z.1 :=
  ⟪∀ i, i∈B ↔ i∈I ∧ ∃ C, rd_entry0_sat_l(i,C,H) ∧ ∃ F∈E, ∃ p∈C, kpair0_sat_l(p,s,F)⟫

include Z in
theorem gh_kw_stem_bits (E I H s : M.Domain) : ∃ B, GhKWStemBits E I H s B := by
  obtainₛ B,read := ⟪i∈I | ∃ C, rd_entry0_sat_l(i,C,H) ∧ ∃ F∈E, ∃ p∈C, kpair0_sat_l(p,s,F)⟫
  exact ⟨B,read⟩

include Z in
theorem gh_kw_stem_bits_hod {p E I H s B : M.Domain} (ord : M.IsOrdinal I) (eOD : Ob_d p E)
    (hOD : Ob_d p H) (sOD : Ob_d p s) (bits : GhKWStemBits E I H s B) : Hb_d p B := by
  let φ : UnarySchema 4 := ⟨closedₛ ghKWStemBits_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun j => [E,I,H,s].get j,fun _ => s⟩
  have ob : Ob_d p B := by
    apply ob_closed_l Z p φ ρ (Fin.cases eOD (Fin.cases (ob_ordinal_l Z p ord)
      (Fin.cases hOD (Fin.cases sOD (fun j => j.elim0)))))
    intro B'
    have rd : φ.denote ρ B' ↔ GhKWStemBits E I H s B' := by
      simp only [φ,schema_eval,ghKWStemBits_sat_l Z]
      rfl
    exact rd.trans ⟨fun h => Z.1.eq_of_same_members B' B fun i => (h i).trans (bits i).symm,
      fun eq => eq.symm ▸ bits⟩
  exact ha_of_members_l Z (oa_bracket_l.mpr ob) (fun i m => ha_ordinal_l Z false p (ord.mem (((bits i).mp m).1)))

theorem gh_kw_bits_agree {w D U S E P O I H B0 B s F p : M.Domain}
    (f : GhKWFrame Z w D U S E P O) (fam : Fn0_d I B0 H)
    (regular : ∀ i C, Rd_entry_d i C H → Regular_d M P O P (fun q => M.mem q C))
    (ss : M.mem s S) (ff : Fn0_d S U F) (pair : KPair_d M p s F) (bits : GhKWStemBits E I H s B)
    (dec : ∀ i C, Rd_entry_d i C H → M.mem p C ∨ Neg_d M P O P (fun q => M.mem q C) p) :
    ∀ i C, Rd_entry_d i C H → (M.mem i B ↔ M.mem p C) := by
  intro i C ic
  constructor
  · intro ib
    obtain ⟨_,C',ic',G,ge,r,rc,rr⟩ := (bits i).mp ib
    obtain rfl := (fn0_function_l K fam).1.2 i C' C ic' ic
    have gf := fn0_of_function_l K ((f.upper G).mp ge)
    obtain ⟨T,tf,lowF,lowG,_⟩ := gh_kw_row_meet Z f.filter.1 ff gf
    obtain ⟨t,tt⟩ := J.total s T
    have tp := gh_kw_pair_member Z f ss tf tt
    have rp := gh_kw_pair_member Z f ss gf rr
    have pp := gh_kw_pair_member Z f ss ff pair
    exact (dec i C' ic).resolve_right (fun neg => neg t
      (gh_kw_below_pair Z f pair tt pp tp (gh_kw_permits_refl Z _ _ _) lowF)
      ((regular i C' ic).1 r t rp (gh_kw_below_pair Z f rr tt rp tp
        (gh_kw_permits_refl Z _ _ _) lowG) rc))
  · intro pc
    exact (bits i).mpr ⟨(fam.bound_l ic).1,C,ic,F,(f.upper F).mpr (fn0_function_l K ff),p,pc,pair⟩

theorem gh_kw_preserve_od_family {w D U S E P O I H B0 s F t p : M.Domain}
    (f : GhKWFrame Z w D U S E P O) (cc : Cc_d w D U) (ord : M.IsOrdinal I)
    (small : M.CardinalLessOrEqual J I w) (fam : Fn0_d I B0 H)
    (regular : ∀ i C, Rd_entry_d i C H → Regular_d M P O P (fun q => M.mem q C))
    (ss : M.mem s S) (ff : Fn0_d S U F) (pair : KPair_d M t s F)
    (eOD : Ob_d p E) (hOD : Ob_d p H) (sOD : Ob_d p s) :
    ∃ B G r, GhKWStemBits E I H s B ∧ Hb_d p B ∧ M.MemberSubset B I ∧
      GhKWFused Z w D U S E I H F G ∧ Fn0_d S U G ∧ KPair_d M r s G ∧ Below_d M P O P r t ∧
      ∀ g : M.Domain → Prop, Generic_d M P O P g → g r →
        ∀ i C, Rd_entry_d i C H → (M.mem i B ↔ ∃ q, g q ∧ M.mem q C) := by
  obtain ⟨B,bits⟩ := gh_kw_stem_bits Z E I H s
  obtain ⟨G,r,fused,gf,paired,below,dec⟩ := gh_kw_simultaneous Z f cc small fam regular ss ff pair
  have agrees := gh_kw_bits_agree Z f fam regular ss gf paired bits dec
  refine ⟨B,G,r,bits,gh_kw_stem_bits_hod Z ord eOD hOD sOD bits,fun i ib => ((bits i).mp ib).1,
    fused,gf,paired,below,fun g gen rg i C ic => (agrees i C ic).trans ⟨fun rc => ⟨r,rg,rc⟩,?_⟩⟩
  rintro ⟨q,qg,qc⟩
  apply (dec i C ic).resolve_right
  intro neg
  obtain ⟨v,vg,vr,vq⟩ := gen.directed r q rg qg
  obtain ⟨vp,vn⟩ := gen.proper v vg
  exact neg v ⟨vp,vn,vr⟩ ((regular i C ic).1 q v (gen.proper q qg).1 ⟨vp,vn,vq⟩ qc)

#print axioms gh_kw_stem_bits_hod
#print axioms gh_kw_preserve_od_family
end UltimateL.Intro.RankMarker
