import UltimateL_WoodinTailDensity
import UltimateL_WoodinBoundedPairJoin
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal

/-! A spare uncountable ground coordinate survives the old collapse,
dominates a specified genuinely new small forcing, and still has its
successor below the inaccessible full height. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Sealing UltimateL.Sealing.Levy
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include C in
private theorem join_ord {α β δ : M.Domain} (od : M.IsOrdinal δ) (ad : M.mem α δ) (bd : M.mem β δ) :
    ∃ θ, M.mem θ δ ∧ M.MemberSubset α θ ∧ M.MemberSubset β θ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (od.mem ad) (od.mem bd) with rfl | ab | ba
  · exact ⟨α,ad,(fun _ h => h),(fun _ h => h)⟩
  · exact ⟨β,bd,(od.mem bd).transitive.memberSubset ab,(fun _ h => h)⟩
  · exact ⟨α,ad,(fun _ h => h),(od.mem ad).transitive.memberSubset ba⟩

private theorem next_cardinal {θ δ : M.Domain} (sl : M.IsStrongLimitCardinal I δ) (td : M.mem θ δ) :
    ∃ κ, M.mem κ δ ∧ M.IsHartogsNumber I κ θ := by
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber Z I θ
  obtain ⟨B,pow⟩ := ZF.exists_powerSet Z θ
  obtain ⟨μ,md,le⟩ := ZF.ordinal_small_bound_l I Z sl.1.1 (sl.2 θ td B pow)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hκ.1 (sl.1.1.mem md) with e | km | mk
  · exact ⟨κ,e.symm ▸ md,hκ⟩
  · exact ⟨κ,sl.1.1.transitive μ md κ km,hκ⟩
  · obtain ⟨m,mf⟩ := (hκ.2 μ (sl.1.1.mem md)).mp mk
    obtain ⟨b,bf⟩ := le
    have back := ZF.exists_compositionInjection Z I bf mf
    exact ((ZF.cardinalLess_powerSet Z I pow).2 (ZF.equinumerous_of_cardinalLessOrEqual Z I
      (ZF.exists_singletonInjectionToPowerSet Z I pow) back)).elim

private theorem initial_size {w α K P U κ : M.Domain} (hw : M.IsOmega w)
    (card : M.IsInfiniteCardinal I w κ) (ak : M.MemberSubset α κ) (l : Levy Z w α K P U) :
    M.CardinalLessOrEqual I P κ := by
  have sm := ZF.exists_inclusionInjection Z I ak
  have ks := ZF.infinite_product_l I Z hw card sm card.2 l.positions
  obtain ⟨X,cart⟩ := ZF.exists_cartesianProduct Z I K α
  have xs := ZF.infinite_product_l I Z hw card ks sm cart
  apply finite_subsets_card_le_l I Z hw card xs
  intro p hp
  have fn := ((l.conditions p).mp hp).1
  refine ⟨?_,fn.2⟩
  intro a ha
  obtain ⟨x,y,e⟩ := fn.1.1.1 a ha
  obtain ⟨hx,hy⟩ := fn.1.2 x y ⟨a,e,ha⟩
  exact (cart a).mpr ⟨x,hx,y,hy,e⟩

variable {w α δ K₀ P₀ U₀ : M.Domain} {L : M.Domain → Prop} (low : Levy Z w α K₀ P₀ U₀)
  (g : Generic_d M P₀ U₀ P₀ L)
local_alias "O" => Levy.poset Z low
local_alias "N" => extension_l M Z P₀ U₀ P₀ L
local_alias "ZN" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
variable (j : FullMap M N) (jg : ∀ x, Gval_d M P₀ U₀ P₀ L x (j.map x))
include jg in
theorem spare_coordinate {D : N.Domain} (hw : M.IsOmega w) (ad : M.mem α δ) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    (small : N.CardinalLess J D (j.map δ)) :
    ∃ κ β, M.mem β δ ∧ M.IsOrdinal β ∧ M.SuccessorOf β κ ∧ M.MemberSubset α κ ∧
      M.IsUncountableCardinal I w κ ∧ N.IsUncountableCardinal J (j.map w) (j.map κ) ∧
      N.CardinalLessOrEqual J D (j.map κ) := by
  have od := sl.1.1
  have odN := image_ordinal_l j.map j.inj j.full Z.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP ZN)) od
  obtain ⟨q,qd,size⟩ := ZF.ordinal_small_bound_l J ZN odN small
  obtain ⟨μ,md,rfl⟩ := (j.full δ q).mp qd
  obtain ⟨η,ed,ae,we⟩ := join_ord C od ad wd
  obtain ⟨θ,td,et,mt⟩ := join_ord C od ed md
  obtain ⟨γ,gd,hg⟩ := next_cardinal C sl td
  obtain ⟨κ,kd,hκ⟩ := next_cardinal C sl gd
  have wg := (hg.2 w (od.mem wd)).mpr (ZF.exists_inclusionInjection Z I (fun x hx => et x (we x hx)))
  have ag := (hg.2 α (od.mem ad)).mpr (ZF.exists_inclusionInjection Z I (fun x hx => et x (ae x hx)))
  have mg := (hg.2 μ (od.mem md)).mpr (ZF.exists_inclusionInjection Z I mt)
  have gk := (hκ.2 γ hg.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have wk := hκ.1.transitive γ gk w wg
  have mk := hκ.1.transitive γ gk μ mg
  have ak := hκ.1.transitive γ gk α ag
  have sm := initial_size C hw ⟨hg.isCardinal Z I,ZF.exists_inclusionInjection Z I
    (hg.1.transitive.memberSubset wg)⟩ (hg.1.transitive.memberSubset ag) low
  obtain ⟨p,lp⟩ := g.inhabited
  obtain ⟨c,ck,_,_⟩ := check_map_l O Z g lp
  have checks x t (ct : Check_d M p x t) : Qval_d M P₀ U₀ P₀ L t (j.map x) :=
    (gval_check_map_l O Z g lp c ck x (j.map x)).mp (jg x) ▸ ck x t ct
  have ckN := small_cardinal_l O C g hw wk gk sm lp j.map j.inj j.full checks (hκ.isCardinal Z I)
  obtain ⟨β,ob,succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) hκ.1
  obtain ⟨ξ,xd,kx⟩ := reg.isLimitOrdinal.2.2 κ kd
  have bx : M.MemberSubset β ξ := by
    intro x h
    rcases (succ x).mp h with h | e
    · exact (od.mem xd).transitive κ kx x h
    · exact (Z.1.eq_of_same_members x κ e).symm ▸ kx
  have bd : M.mem β δ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ob (od.mem xd) with e | lt | gt
    · exact e.symm ▸ xd
    · exact od.transitive ξ xd β lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ξ (bx ξ gt)).elim
  obtain ⟨a,ai⟩ := size
  obtain ⟨b,bi⟩ := ZF.exists_inclusionInjection ZN J (ckN.1.transitive.memberSubset (j.mem.mpr mk))
  exact ⟨κ,β,bd,ob,succ,hκ.1.transitive.memberSubset ak,⟨hκ.isCardinal Z I,wk⟩,
    ⟨ckN,j.mem.mpr wk⟩,ZF.exists_compositionInjection ZN J ai bi⟩

end UltimateL.Intro.WeakCollapse.OrdinaryTailProof
