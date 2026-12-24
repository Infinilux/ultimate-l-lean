import UltimateL_RelativeTrace
import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal

/-! Pulling a cardinal bound back across the actual collapse does not
mean pulling an arbitrary new injection back. The only graph sent
through the full map is an old graph contradicting the new bound.
Preservation of the old second Hartogs ordinal is a real hypothesis
in the general statement and a small-forcing theorem in the wrapper. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
/-- The Baire reals inject into the internal powerset of the true ω.
First use their graphs in ω × ω, then a genuine internal coding
injection from that product to ω. -/
theorem gh_larson_baire_le_power_omega {w R P : M.Domain}
    (real : Baire_d J w R) (power : M.IsPowerSetOf P w) :
    M.CardinalLessOrEqual J R P := by
  obtain ⟨A,prod⟩ := ZF.exists_cartesianProduct Z J w w
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z A
  have sub : M.MemberSubset R Q := by
    intro x xr
    have f := fn0_of_function_l K ((real.2 x).mp xr)
    apply (pow x).mpr
    intro p px
    obtain ⟨i,iw,a,aw,pa⟩ := f.1 p px
    exact (prod p).mpr ⟨i,iw,a,aw,pa⟩
  obtain ⟨r,rq⟩ := ZF.exists_inclusionInjection Z J sub
  have ww : M.CardinalLessOrEqual J w w :=
    ZF.exists_inclusionInjection Z J (show M.MemberSubset w w from fun _ => id)
  have inf : M.IsInfiniteCardinal J w w := ⟨ZF.omega_cardinal_l J Z real.1,ww⟩
  obtain ⟨a,aw⟩ := ZF.infinite_product_l J Z real.1 inf ww ww prod
  obtain ⟨g,gf⟩ := ZF.power_injection_l J Z pow power aw
  exact ZF.exists_compositionInjection Z J rq gf

include Z in
/-- Native CH bounds Baire, with no convention identifying a real
graph definitionally with a subset of ω. -/
theorem gh_larson_ch_baire_bound {w R Ω : M.Domain}
    (real : Baire_d J w R) (h : M.IsHartogsNumber J Ω w) (ch : CH_d J) :
    M.CardinalLessOrEqual J R Ω := by
  obtain ⟨v,P,ν,hv,pow,hν,bound⟩ := ch
  obtain rfl := hv.eq_l Z.1 real.1
  have e : ν = Ω := Z.1.eq_of_same_members ν Ω (fun α => ⟨fun m => by
    have o := hν.1.mem m
    exact (h.2 α o).mpr ((hν.2 α o).mp m),fun m => by
    have o := h.1.mem m
    exact (hν.2 α o).mpr ((h.2 α o).mp m)⟩)
  subst ν
  obtain ⟨a,ap⟩ := gh_larson_baire_le_power_omega Z real pow
  obtain ⟨b,bΩ⟩ := bound
  exact ZF.exists_compositionInjection Z J ap bΩ

/-- Rejecting the next wellordered cardinal suffices for an old
internal size bound. The ground chooses its own cardinal representative. -/
theorem gh_larson_ground_bound_of_no_hartogs (C : M.Models ZFC)
    {X κ η : M.Domain}
    (h : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η κ)
    (no : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η X) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X κ := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨δ,card,bj⟩ := ZFC.cardinal_rep_l I C X
  obtain ⟨f,forward⟩ := bj
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) card.1 h.1 with e|lt|gt
  · subst δ
    exact (no ⟨f,forward.1⟩).elim
  · obtain ⟨b,bb⟩ := (h.2 δ card.1).mp lt
    obtain ⟨g,back⟩ := ZF.exists_inverseBijection Z I forward
    exact ZF.exists_compositionInjection Z I back.1 bb
  · obtain ⟨a,aa⟩ := ZF.exists_inclusionInjection Z I (card.1.transitive.memberSubset gt)
    exact (no (ZF.exists_compositionInjection Z I aa forward.1)).elim

/-- The exact full-map argument: CH bounds the image of the old set,
but the only injection transported along the map is a hypothetical
old injection from the ground Hartogs successor into X. -/
theorem gh_larson_ground_bound_of_fullmap_ch (C : M.Models ZFC) (W : N.Models ZF)
    (e : FullMap M N) {w R : N.Domain} {X κ η : M.Domain}
    (old : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η κ)
    (real : Baire_d (kp_pair_l (ZF.modelsKP W)) w R)
    (first : N.IsHartogsNumber (kp_pair_l (ZF.modelsKP W)) (e.map κ) w)
    (ch : CH_d (kp_pair_l (ZF.modelsKP W)))
    (coding : N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) (e.map X) R)
    (noCollapse : ¬ N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) (e.map η) (e.map κ)) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X κ := by
  let L := kp_pair_l (ZF.modelsKP W)
  apply gh_larson_ground_bound_of_no_hartogs C old
  rintro ⟨q,qf⟩
  obtain ⟨f,ff⟩ := coding
  obtain ⟨g,gg⟩ := gh_larson_ch_baire_bound W real first ch
  have qN := image_injection_l (hEN := W.1) (hPN := KP.exists_pair (ZF.modelsKP W))
    e.map e.inj e.full qf
  obtain ⟨p,pp⟩ := ZF.exists_compositionInjection W L qN ff
  exact noCollapse (ZF.exists_compositionInjection W L pp gg)

/-- A preserved old Hartogs-successor cardinal remains the actual
Hartogs successor of the image of the old base. All its proper
initial segments come from the old ordinal by fullness. -/
theorem gh_larson_preserved_hartogs (W : N.Models ZF) (e : FullMap M N)
    {κ η : M.Domain}
    (old : M.IsHartogsNumber J η κ) (lt : M.mem κ η)
    (preserved : N.IsCardinal (kp_pair_l (ZF.modelsKP W)) (e.map η)) :
    N.IsHartogsNumber (kp_pair_l (ZF.modelsKP W)) (e.map η) (e.map κ) := by
  let L := kp_pair_l (ZF.modelsKP W)
  refine ZF.hartogs_bound_l L W preserved.1 ?_
    (ZF.cardinal_not_le_member_l L W preserved (e.mem.mpr lt))
  intro α al
  obtain ⟨a,an,rfl⟩ := (e.full η α).mp al
  obtain ⟨f,ff⟩ := (old.2 a (old.1.mem an)).mp an
  exact ⟨e.map f,image_injection_l e.map e.inj e.full ff⟩

section Generic
variable {B L top : M.Domain} {G : M.Domain → Prop}
variable (O : Cond_order_d M B L top) (C : M.Models ZFC) (g : Generic_d M B L top G)
local_alias "ZG" => ZFC.models_zf_l C
local_alias "JG" => kp_pair_l (ZF.modelsKP ZG)
local_alias "E" => extension_l M ZG B L top G
local_alias "ZE" => preserves_zf_l O ZG g
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)

/-- An actual small collapse cannot destroy the second ground
cardinal. This makes the above pullback unconditional on a separately
postulated preservation assertion for that cardinal. The actual
real coding and CH in the collapse remain precisely the inputs. -/
theorem gh_larson_small_collapse_ground_bound_ch
    {ω κ κp κpp X b : M.Domain} {v R : E.Domain}
    (hw : M.IsOmega ω) (hi : M.IsInfiniteCardinal JG ω κp)
    (s₁ : M.IsHartogsNumber JG κp κ) (s₂ : M.IsHartogsNumber JG κpp κp)
    (size : M.CardinalLessOrEqual JG B κp)
    (gb : G b) (e : FullMap M E)
    (eval : ∀ a s, Check_d M b a s → Qval_d M B L top G s (e.map a))
    (real : Baire_d JE v R) (first : E.IsHartogsNumber JE (e.map κp) v)
    (ch : CH_d JE) (coding : E.CardinalLessOrEqual JE (e.map X) R) :
    M.CardinalLessOrEqual JG X κp := by
  have κpκpp := (s₂.2 κp s₁.1).mpr
    (ZF.exists_inclusionInjection ZG JG (show M.MemberSubset κp κp from fun _ => id))
  have ωκpp := (s₂.2 ω (hw.isOrdinal (ZF.modelsKP ZG))).mpr hi.2
  have preserved := small_cardinal_l O C g hw ωκpp κpκpp size gb e.map e.inj e.full eval
    (s₂.isCardinal ZG JG)
  have h₂ := gh_larson_preserved_hartogs ZG ZE e s₂ κpκpp preserved
  exact gh_larson_ground_bound_of_fullmap_ch C ZE e s₂ real first ch coding
    (h₂.not_cardinalLessOrEqual (ZF.modelsKP ZE))

end Generic

#print axioms gh_larson_baire_le_power_omega
#print axioms gh_larson_ch_baire_bound
#print axioms gh_larson_ground_bound_of_no_hartogs
#print axioms gh_larson_ground_bound_of_fullmap_ch
#print axioms gh_larson_preserved_hartogs
#print axioms gh_larson_small_collapse_ground_bound_ch
end UltimateL.Intro.RankMarker
