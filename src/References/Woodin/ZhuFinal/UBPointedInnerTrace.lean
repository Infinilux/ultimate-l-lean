import UBPointedInnerReal
import ColumnActualPositiveTraceCapture
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N E : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (ZE : E.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 3000000

/-- One actual pointed-generic extension of the same-real inner
model contains the exact ground trace A, provided the actual
9.6.4 trace is in L(S_infinity,x_G). The old-real intersection
is constructed internally and its image equals the original A. -/
theorem vp_inner_trace_capture (j : FullMap N M) (e : FullMap M E)
    {w R F U Q0 L0 : N.Domain} {Q L A : M.Domain} {G r a : E.Domain}
    (real : Baire_d J (j.map w) (j.map R))
    (perfect : ∀ t,N.mem t Q0 → VpPerfectTree (M:=N) R F t)
    (qeq : j.map Q0=Q)
    (ordeq : ∀ t u,N.mem t Q0 → N.mem u Q0 →
      (Rd_entry_d t u L0 ↔ Rd_entry_d (j.map t) (j.map u) L))
    (qo : Cond_order_d N Q0 L0 Q0)
    (ords : ∀ b,M.IsOrdinal b → ∃ b0,j.map b0=b)
    (outerOrd : ∀ b,E.IsOrdinal b → ∃ b0,M.IsOrdinal b0 ∧ e.map b0=b)
    (gsub : E.MemberSubset G (e.map Q))
    (gen : Generic_d M Q L Q (fun t=>E.mem (e.map t) G))
    (rf : E.IsSetFunctionFromTo JE r (e.map (j.map w)) (e.map (j.map w)))
    (vote : ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n (j.map w) ∧
      ∃ t,E.mem (e.map t) G ∧ VpTreeVote (M:=M) (j.map R) (j.map F) t n v)
    (tr : ∀ T,Seed (M:=E) (e.map (j.map U)) r T → La_d T a)
    (asub : M.MemberSubset A (j.map R))
    (atr : ∀ x,M.mem x (j.map R) → (E.mem (e.map x) a ↔ M.mem x A)) :
    let G0 := fun t : N.Domain => E.mem (e.map (j.map t)) G
    let V := extension_l N W Q0 L0 Q0 G0
    ∃ (b : N.Domain) (h : FullMap V E) (u : V.Domain),N.mem b Q0 ∧
      (∀ x s y,Check_d N b x s → Qval_d N Q0 L0 Q0 G0 s y → h.map y=e.map (j.map x)) ∧
      h.map u=e.map A := by
  let G0 := fun t : N.Domain=>E.mem (e.map (j.map t)) G
  let V := extension_l N W Q0 L0 Q0 G0
  let ej : FullMap N E := j.composed e
  have gsub' : E.MemberSubset G (ej.map Q0) := by
    change E.MemberSubset G (e.map (j.map Q0))
    rw [qeq]
    exact gsub
  have gen0 : Generic_d N Q0 L0 Q0 G0 := vp_generic_reflect Z W j qeq ordeq gen
  obtain ⟨ZV,b,k,h,H,bG,law,align,Galign,kord,konto,read⟩ := vp_zf_generic_envelope W ZE ej qo gsub' gen0
  have align' x : h.map (k.map x)=e.map (j.map x) := align x
  obtain ⟨r0,er0⟩ := vp_inner_generic_real Z W ZE ZV j e k h align' Galign real perfect
    (qeq.symm ▸ gsub) rf vote
  have ords' : ∀ x,E.IsOrdinal x → ∃ x0,h.map x0=x := by
    intro x ox
    obtain ⟨b0,b0o,eb⟩ := outerOrd x ox
    obtain ⟨c0,ec⟩ := ords b0 b0o
    exact ⟨k.map c0,(align' c0).trans ((congrArg e.map ec).trans eb)⟩
  obtain ⟨T0,seed0⟩ := seed_exists ZV (k.map U) r0
  have seedE := vp_seed_image ZE ZV h seed0
  have seedE' : Seed (M:=E) (e.map (j.map U)) r (h.map T0) :=
    align' U ▸ er0 ▸ seedE
  obtain ⟨a0,ea⟩ := la_full_image_contains ZV ZE h ords' (tr (h.map T0) seedE')
  let RR := k.map R
  obtainₛ u,ur := ⟪x ∈ RR | x ∈ a0⟫
  have eu : h.map u=e.map A := by
    apply ZE.1.eq_of_same_members
    intro x
    constructor
    · intro xu
      obtain ⟨x0,x0u,ex⟩ := (h.full u x).mp xu
      obtain ⟨x0r,x0a⟩ := (ur x0).mp x0u
      obtain ⟨t,tr,et⟩ := (k.full R x0).mp x0r
      subst x0
      have xa : E.mem (e.map (j.map t)) a := by
        rw [←align' t,←ea]
        exact h.mem.mpr x0a
      exact (ex ▸ (align' t).symm) ▸ e.mem.mpr ((atr (j.map t) (j.mem.mpr tr)).mp xa)
    · intro xa
      obtain ⟨xM,xMa,ex⟩ := (e.full A x).mp xa
      obtain ⟨x0,x0R,jx⟩ := (j.full R xM).mp (asub xM xMa)
      subst xM
      have inA : E.mem (e.map (j.map x0)) a := (atr _ (j.mem.mpr x0R)).mpr xMa
      have ina0 : V.mem (k.map x0) a0 := h.mem.mp (ea.symm ▸ (align' x0).symm ▸ inA)
      exact ((align' x0).trans ex) ▸ h.mem.mpr ((ur _).mpr ⟨k.mem.mpr x0R,ina0⟩)
  refine ⟨b,h,u,(gen0.proper b bG).1,?_,eu⟩
  intro x s y sx sy
  exact checked_name_matches_ground_anchor ZE W ej qo gsub' gen0 bG h law sx sy

#print axioms vp_inner_trace_capture
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
