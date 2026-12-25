import UltimateL_WoodinGHSlidingPair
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
variable {o v : M.Domain}


variable {p' r' n' Y' : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (zw : M.mem z w) (ow : M.mem o w) (ew : M.mem e w)
    (zo : z ≠ o) (ze : z ≠ e) (oe : o ≠ e)
    (rr : M.mem r R) (rs : M.mem r' R)
    (pow : GhSlidingPower (M:=M) R U P)


include Z in
/-- The tuple of rank representatives is chosen only over an internally
finite domain in N. No uniform choice over ζ is needed. -/
theorem gh_wide_align_exists (hw : M.IsOmega w) (nw : M.mem n w)
    (pf : M.IsSetFunctionFromTo J p n D) (ff : M.IsSetFunctionFromTo J F D ζ)
    (onto : ∀ i, M.mem i ζ → ∃ Y, M.mem Y P ∧ Rd_entry_d Y i H)
    (words : Fseq_space_d J w P L) :
    ∃ Y, M.mem Y L ∧ GhWideAlign (M:=M) n P D ζ p Y H F := by
  obtainₛ V,un := ⟪n ∪ P⟫
  obtainₛ A,_rel,pairs := ⟪i,v ∈ V | ∃ d ∈ D, ∃ a ∈ ζ,
    rd_entry0_sat_l(i,d,p) ∧ rd_entry0_sat_l(d,a,F) ∧ rd_entry0_sat_l(v,a,H)⟫ using J
  obtain ⟨Y,yf,pick⟩ := ZF.finite_choice_l J Z hw nw (R:=A) (Y:=P) (by
    intro i il
    obtain ⟨d,dd,idp⟩ := pf.2.2 i il
    obtain ⟨a,az,da⟩ := ff.2.2 d dd
    obtain ⟨v,vp,va⟩ := onto a az
    exact ⟨v,vp,(pairs i v).mpr ⟨(un i).mpr (.inl il),(un v).mpr (.inr vp),
      d,dd,a,az,idp,da,va⟩⟩)
  refine ⟨Y,(words Y).mpr ⟨n,nw,yf⟩,fn0_of_function_l K pf,fn0_of_function_l K yf,?_⟩
  intro i il
  obtain ⟨v,vp,t,it,ty⟩ := yf.2.2 i il
  obtain ⟨d,dd,a,az,idp,da,va⟩ := ((pairs i v).mp ⟨t,it,pick t ty⟩).2.2
  exact ⟨d,dd,a,az,v,vp,idp,da,⟨t,it,ty⟩,va⟩

include Z real idx zw ow ew rr pow in
set_option maxHeartbeats 2400000 in
theorem gh_wide_code_exists
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (ru : M.mem R U) (du : M.mem D U) (pu : M.mem P U) (gu : M.mem G U)
    (lu : M.mem L U) (words : Fseq_space_d J w P L)
    (ff : M.IsSetFunctionFromTo J F D ζ)
    (onto : ∀ i, M.mem i ζ → ∃ Y, M.mem Y P ∧ Rd_entry_d Y i H)
    (pw : M.mem p U) (nw : M.mem n w) (pf : M.IsSetFunctionFromTo J p n D) :
    ∃ B, M.mem B P ∧ GhWideCode (M:=M) w f g R z o e D P G ζ H F L p r B := by
  obtain ⟨Y,yl,ok⟩ := gh_wide_align_exists Z real.1 nw pf ff onto words
  have tu := ja_transitive_l S P₀ tr lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  have fU := tu R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gU := tu R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  let φ : Delta0UnarySchema 13 := {
    code := closedₛ ghWideBit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
      (.bound 12) (.bound 13) .newest
    delta0 := deltaₛ gh_wide_bit_delta .. }
  let ρ : Env M 13 := ⟨fun i => [w,f,g,R,z,o,e,D,P,G,p,r,Y].get i,fun _ => w⟩
  have vals : ∀ i, M.mem (ρ.bound i) U := Fin.cases wu (Fin.cases fU (Fin.cases gU
    (Fin.cases ru (Fin.cases (tu w wu z zw) (Fin.cases (tu w wu o ow)
      (Fin.cases (tu w wu e ew) (Fin.cases du (Fin.cases pu (Fin.cases gu
        (Fin.cases pw (Fin.cases (tu R ru r rr) (Fin.cases (tu L lu Y yl)
          (fun i => i.elim0)))))))))))))
  obtain ⟨B,bu,row⟩ := plain_jensen_limit_separation Z lim tr lev ru φ ρ vals
  have read c : M.mem c B ↔ M.mem c R ∧ GhWideBit w f g R z o e D P G p r Y c := by
    rw [row]
    simp only [φ,schema_read,ghWideBit_sat_l Z.1]
    rfl
  exact ⟨B,(pow B).mpr ⟨bu,fun c cb => ((read c).mp cb).1⟩,n,nw,Y,yl,ok,
    fun c cr => (read c).trans (and_iff_right cr)⟩

#print axioms gh_wide_code_exists
end UltimateL.Intro.RankMarker
