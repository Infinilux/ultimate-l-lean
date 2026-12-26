import UBDerivedLevyCommonTree
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
set_option maxHeartbeats 7000000

set_predicate VpReverseValue / vp_reverse_value_m (f d i a) in M :=
  ⟪entry_sat_l(a,i,f)∨((¬∃ b,entry_sat_l(b,i,f))∧Formula.satisfies_extensionalEq_iff_eq(a,d))⟫

include Z in
theorem vp_injection_nonempty_surj {D X: M.Domain} (inj:M.CardinalLessOrEqual I D X)
    (ne:∃ d,M.mem d D) :
    ∃ s,M.IsSetFunctionFromTo I s X D∧M.IsSetSurjectiveOnto I s X D := by
  obtain ⟨d,dD⟩ := ne
  obtain ⟨f,fi⟩ := inj
  let ρ : Env M 2 := ⟨fun i=>[f,d].get i,fun _=>d⟩
  let φ : BinarySchema 2 := {code:=closedₛ vp_reverse_value_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have sat i a : φ.denote ρ i a↔VpReverseValue f d i a := by
    simp only [φ,schema_eval]; exact vp_reverse_value_sat_l Z.1 _ _ _ _ _
  obtain ⟨s,sf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source:=X) (target:=D)
    (fun i iX=>by
      by_cases h:∃ a,Entry_d M a i f
      · obtain ⟨a,ai⟩ := h; exact ⟨a,(sat i a).mpr (.inl ai)⟩
      · exact ⟨d,(sat i d).mpr (.inr ⟨h,rfl⟩)⟩)
    (fun i _ a b ha hb=>by
      rcases (sat i a).mp ha with ha|⟨ha,ae⟩ <;> rcases (sat i b).mp hb with hb|⟨hb,be⟩
      · exact fi.2 a b i ha hb
      · exact (hb ⟨a,ha⟩).elim
      · exact (ha ⟨b,hb⟩).elim
      · exact ae.trans be.symm)
    (fun i a _ ha=>((sat i a).mp ha).elim (fun ai=>fi.1.input_mem_of_pairMember ai) (fun ⟨_,eq⟩=>eq.symm ▸ dD))
  exact ⟨s,sf,fun a aD=>by
    obtain ⟨i,iX,ai⟩ := fi.1.2.2 a aD
    exact ⟨i,iX,(read i a).mpr ⟨iX,(sat i a).mpr (.inl ai)⟩⟩⟩

include Z ZE in
theorem vp_supply_hartogs_exact (e:FullMap M E) {w h:M.Domain} {T:E.Domain}
    {ω A A₀ P L lam:(hb_model_l ZE T).Domain}
    (hw:M.IsOmega w) (hart:M.IsHartogsNumber I h w)
    (supply:VpHODCollapseSupply Z ZE e T w ω A A₀ P L)
    (sup:∀ ξ:(hb_model_l ZE T).Domain,(hb_model_l ZE T).mem ξ lam↔
      ∃ i κ,(hb_model_l ZE T).mem i ω∧Entry_d (hb_model_l ZE T) i κ A∧(hb_model_l ZE T).mem ξ κ)
    (ol:(hb_model_l ZE T).IsOrdinal lam) :
    lam.val=e.map h := by
  -- Keep the existing public parameter for compatibility.
  have _ := ol
  let W := hb_model_l ZE T
  let ZW := hb_model_zf_l ZE T
  let KW := ZF.modelsKP ZW
  let J := kp_pair_l KW
  let j : FullMap W E := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have omega_eq : j.map ω=e.map w := (image_omega_kp_l j.map j.inj j.full ZW KE supply.omega).eq_l ZE.1
    (image_omega_kp_l e.map e.inj e.full Z KE hw)
  have hOrd := (KP.kp_ord_image_l K KE e.map e.inj e.full).mp hart.1
  apply ZE.1.eq_of_same_members
  intro a
  constructor
  · intro al
    obtain ⟨b,bl,rfl⟩ := (j.full lam a).mp al
    obtain ⟨i,κ,iw,ik,bκ⟩ := (sup b).mp bl
    obtain ⟨wκ,rκ,sκ,χ,eχ,χw⟩ := supply.inaccessible i κ ik
    have oκ := (KP.kp_ord_image_l KW KE j.map j.inj j.full).mp rκ.isCardinal.1
    have oκ' : E.IsOrdinal κ.val := oκ
    have oχ := (KP.kp_ord_image_l K KE e.map e.inj e.full).mpr (eχ.symm ▸ oκ')
    have χh := (hart.2 χ oχ).mpr χw
    exact hOrd.transitive (e.map χ) (e.mem.mpr χh) b.val (eχ.symm ▸ (j.mem.mpr bκ))
  · intro ah
    obtain ⟨χ,χh,rfl⟩ := (e.full h a).mp ah
    have oχ := hart.1.mem χh
    have χw := (hart.2 χ oχ).mp χh
    have hχ : Hb_d T (e.map χ) := ha_ordinal_l ZE false T ((KP.kp_ord_image_l K KE e.map e.inj e.full).mp oχ)
    let χ' : W.Domain := ⟨e.map χ,hχ⟩
    obtain ⟨o,oe,ow⟩ := supply.omega.1.1
    by_cases ne:∃ b,M.mem b χ
    · obtain ⟨f,ff,fs⟩ := vp_injection_nonempty_surj Z χw ne
      obtain ⟨i,κ,iw,oi,ik,χκ⟩ := supply.cofinal χ f oχ ff fs o ow
      exact j.mem.mpr ((sup χ').mpr ⟨i,κ,iw,ik,χκ⟩)
    · obtain ⟨κ,κA,ik⟩ := supply.fn.2.2 o ow
      have eχempty : ∀ a: E.Domain,¬E.mem a (e.map χ) := fun a ha=>by
        obtain ⟨b,bχ,_⟩ := (e.full χ a).mp ha
        exact ne ⟨b,bχ⟩
      have oempty : ∀ a:E.Domain,¬E.mem a (j.map o) := fun a ha=>by
        obtain ⟨b,bo,_⟩ := (j.full o a).mp ha
        exact oe b bo
      have Eq : e.map χ=j.map o := ZE.1.eq_of_same_members _ _ fun a=>⟨fun h=>(eχempty a h).elim,fun h=>(oempty a h).elim⟩
      have Eq' : χ'=o := Subtype.ext Eq
      exact j.mem.mpr ((sup χ').mpr ⟨o,κ,ow,ik,Eq'.symm ▸ (supply.inaccessible o κ ik).2.1.isCardinal.1.transitive ω (supply.inaccessible o κ ik).1 o ow⟩)

#print axioms vp_supply_hartogs_exact
end UltimateL.HODSeat.RelativeDegree.Vopenka
