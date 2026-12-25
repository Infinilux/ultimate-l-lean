import UltimateL_WoodinGHSlidingPayload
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


set_predicate GhWideValue / ghWideValue_m (w f g R z o e D P G ζ H F L T Q C B y) in M :=
  ⟪∃ p ∈ T, ∃ r ∈ R, GhWideCode(w,f,g,R,z,o,e,D,P,G,ζ,H,F,L,p,r,B) ∧
    GhBoundedNameVal(Q,C,p,r,y)⟫

theorem gh_wide_value_delta {n} (w f g R z o e D P G ζ H F L T Q C B y : Term n) :
    (ghWideValue_m w f g R z o e D P G ζ H F L T Q C B y).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (gh_wide_code_delta ..) (ghBoundedNameVal_delta ..)

include Z real idx zw ow ew zo ze oe pow in
set_option maxHeartbeats 4500000 in
/-- A table of all successfully read input names. Both the finite
ordinal address and the real payload are recovered from one real set. -/
theorem gh_wide_values
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (ru : M.mem R U) (du : M.mem D U) (pu : M.mem P U) (gu : M.mem G U)
    (zu : M.mem ζ U) (hu : M.mem H U) (fu : M.mem F U)
    (gf : M.IsSetFunctionFromTo J G D w) (ff : M.IsSetFunctionFromTo J F D ζ)
    (onto : ∀ i, M.mem i ζ → ∃ Y, M.mem Y P ∧ Rd_entry_d Y i H)
    (single : ∀ Y i j, M.mem Y P → M.mem i ζ → M.mem j ζ →
      Rd_entry_d Y i H → Rd_entry_d Y j H → i=j)
    (pair : ∀ d e k i, Rd_entry_d d k G → Rd_entry_d e k G →
      Rd_entry_d d i F → Rd_entry_d e i F → d=e)
    (xu : M.mem X U) (tu : M.mem T U) (cu : M.mem C U)
    (terms : Fseq_space_d J w D T)
    (names : ∀ y, M.mem y X → ∃ p, M.mem p T ∧ ∃ r, M.mem r R ∧ GhLocalNameVal (M:=M) C p r y)
    (unique : ∀ p r y y', GhLocalNameVal (M:=M) C p r y →
      GhLocalNameVal (M:=M) C p r y' → y=y') :
    ∃ V, M.mem V U ∧
      (∀ B y y', Rd_entry_d B y V → Rd_entry_d B y' V → y=y') ∧
      ∀ y, M.mem y X → ∃ B, M.mem B P ∧ Rd_entry_d B y V := by
  have trans := ja_transitive_l S P₀ tr lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨Q,qu,prod⟩ := gh_club_product Z rud tu ru
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨L,lu,words⟩ := gh_local_finite_word_space Z real.1 lim tr lev wu pu
  have fU := trans R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gU := trans R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  let φ : Delta0BinarySchema 17 := {
    code := closedₛ ghWideValue_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
      (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17)
      (.bound 18) (.bound 1) .newest
    delta0 := deltaₛ gh_wide_value_delta .. }
  let ρ : Env M 17 := ⟨fun i => [w,f,g,R,z,o,e,D,P,G,ζ,H,F,L,T,Q,C].get i,fun _ => w⟩
  have vals : ∀ i, M.mem (ρ.bound i) U := Fin.cases wu (Fin.cases fU (Fin.cases gU
    (Fin.cases ru (Fin.cases (trans w wu z zw) (Fin.cases (trans w wu o ow)
      (Fin.cases (trans w wu e ew) (Fin.cases du (Fin.cases pu (Fin.cases gu
        (Fin.cases zu (Fin.cases hu (Fin.cases fu (Fin.cases lu (Fin.cases tu
          (Fin.cases qu (Fin.cases cu (fun i => i.elim0)))))))))))))))))
  obtain ⟨V,vu,row⟩ := gh_sliding_relation Z lim tr lev φ ρ pu xu vals
  have read B y : Rd_entry_d B y V ↔ M.mem B P ∧ M.mem y X ∧
      GhWideValue w f g R z o e D P G ζ H F L T Q C B y := by
    rw [row]
    simp only [φ,schema_eval,ghWideValue_sat_l Z.1]
    rfl
  refine ⟨V,vu,?_,?_⟩
  · intro B y y' hit hit'
    obtain ⟨_,_,p,_,r,rr,code,a,_,apr,ay⟩ := (read B y).mp hit
    obtain ⟨_,_,p',_,r',rr',code',b,_,bpr,by'⟩ := (read B y').mp hit'
    obtain ⟨rfl,rfl⟩ := gh_wide_code_unique Z real idx zw ow ew zo ze oe rr rr' pow
      gf single pair code code'
    exact unique p r y y' ⟨a,apr,ay⟩ ⟨b,bpr,by'⟩
  intro y yx
  obtain ⟨p,pt,r,rr,a,apr,ay⟩ := names y yx
  obtain ⟨n,nw,pf⟩ := (terms p).mp pt
  obtain ⟨B,bp,code⟩ := gh_wide_code_exists Z real idx zw ow ew rr pow lim tr lev ru du pu gu
    lu words ff onto (trans T tu p pt) nw pf
  exact ⟨B,bp,(read B y).mpr ⟨bp,yx,p,pt,r,rr,code,a,
    (prod a).mpr ⟨p,pt,r,rr,apr⟩,apr,ay⟩⟩

#print axioms gh_wide_values
end UltimateL.Intro.RankMarker
