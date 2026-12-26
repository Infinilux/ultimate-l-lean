import UltimateL_WoodinGHWoodinProductFactorValue
import UltimateL_WoodinGHWoodinProductFactorRecover
import UltimateL_WoodinGHLarsonFibreAtomic

/-! # The genuine bounded factor in the same ambient universe

Its generic is a separation on the same *actual* original filter. The
resulting name extension fixes the intermediate ground and recovers the
whole large extension, not just a copy isomorphic over the old ground.
In particular it carries the very same new witnesses (including reals). -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal BooleanZF
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
variable (e : FullMap N M) {B R z Q S v κ : N.Domain} {G F : M.Domain}
local_alias "G₁" => fun q => M.mem (e.map q) G
local_alias "G₀" => fun q => M.mem (e.map q) F
local_alias "E" => extension_l N W B R z G₁
local_alias "E₀" => extension_l N W Q S v G₀
set_option maxHeartbeats 1600000

include Z in
theorem native_factor (ba : Boolean_d I B R z) (ord : Cond_order_d N Q S v)
    (gen : Generic_d N B R z G₁) (sm : Generic_d N Q S v G₀)
    (bigBound : M.MemberSubset G (e.map B)) (smallBound : M.MemberSubset F (e.map Q))
    (j : FullMap E M) (k : FullMap E₀ M)
    (bigFix : ∀ a y, Gval_d N B R z G₁ a y → j.map y=e.map a)
    (smallFix : ∀ a y, Gval_d N Q S v G₀ a y → k.map y=e.map a)
    (bigRead : ∀ t y, Qval_d N B R z G₁ t y → GhLarsonFibreValue e B t G (j.map y))
    (bigPresent : ∃ y, j.map y=G) (smallPresent : ∃ y, j.map y=F)
    (between : ∀ a, ∃ b, j.map b = k.map a) (size : N.CardinalLessOrEqual I B κ) :
    let V := preserves_zf_l ord W sm
    ∃ (Q' T' b μ : E₀.Domain) (A : M.Domain), k.map μ=e.map κ ∧ Cond_order_d E₀ Q' T' Q' ∧
      E₀.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP V)) Q' μ ∧ M.MemberSubset A (k.map Q') ∧
      (∀ y, E₀.mem y Q' → Entry_d E₀ y b T') ∧ M.mem (k.map b) A ∧
      let H := fun p => M.mem (k.map p) A
      let E₂ := extension_l E₀ V Q' T' Q' H
      Generic_d E₀ Q' T' Q' H ∧ ∃ (l : FullMap E₂ M),
        (∀ a y, Gval_d E₀ Q' T' Q' H a y → l.map y=k.map a) ∧
        (∃ m : FullMap E E₂, ∀ a, l.map (m.map a)=j.map a) ∧
        ∃ n : FullMap E₂ E, ∀ b, j.map (n.map b)=l.map b := by
  let V := preserves_zf_l ord W sm
  let O := cond_order_l N W.1 (KP.exists_pair K) ba
  let W₁ := preserves_zf_l O W gen
  obtain ⟨p,C,c,i,hp,cone,hc,_,_,checks,Y,T,U,OY,bound,generic,read,top,order,_⟩ :=
    factored_value W e ba ord gen sm smallBound j bigFix smallPresent size
  have same (a : N.Domain) : k.map (i a)=e.map a := by
    obtain ⟨t,ta,_,_⟩ := zf_check_l N W (sm.proper c hc).1 a
    exact smallFix a _ ⟨c,t,hc,ta,checks a t ta⟩
  let C' := e.map C
  obtainₛ A,cut := ⟪y ∈ G | y ∈ C'⟫ via₀ (ZF.modelsKP Z)
  have point (y : E₀.Domain) : U y ↔ M.mem (k.map y) A := by
    refine (read y).trans ⟨?_,?_⟩
    · rintro ⟨q,qc,gq,rfl⟩
      exact (cut _).mpr ⟨(same q).symm ▸ gq,(same q).symm ▸ e.mem.mpr qc⟩
    · intro h
      obtain ⟨yg,yc⟩ := (cut _).mp h
      obtain ⟨q,qc,eq⟩ := (e.full C _).mp yc
      exact ⟨q,qc,eq.symm ▸ yg,k.inj ((same q).trans eq)⟩
  have Aab : M.MemberSubset A (k.map Y) := by
    intro y ya
    obtain ⟨q,qc,rfl⟩ := (e.full C y).mp ((cut y).mp ya).2
    have acc := (read (i q)).mpr ⟨q,qc,((cut _).mp ya).1,rfl⟩
    exact (same q) ▸ k.mem.mpr (generic.proper _ acc).1
  let H := fun y => M.mem (k.map y) A
  have eq : U = H := funext fun y => propext (point y)
  have good : Generic_d E₀ Y T Y H := eq ▸ generic
  let E₂ := extension_l E₀ V Y T Y H
  let W₂ := preserves_zf_l OY V good
  obtain ⟨l,h,lh,lf,lr⟩ := gh_larson_fibre_extension_grounded Z V k OY Aab good
  obtain ⟨a,ha⟩ := good.inhabited
  obtain ⟨η,cf,ff,fi⟩ := check_map_l OY V good ha
  let i' : FullMap E₀ E₂ := ⟨η,fi,ff⟩
  have ag (b : E₀.Domain) := lf b (η b) ((gval_check_map_l OY V good ha η cf b _).mpr rfl)
  have ground (b : N.Domain) : ∃ a, l.map a=e.map b := ⟨η (i b),(ag _).trans (same b)⟩
  have large := recover_cone Z W W₂ e l gen bigBound hp cone cut (ground B) (ground R) ⟨h,lh⟩
  obtain ⟨j',jj⟩ := gh_larson_full_factor e l ground
  have forward := gh_larson_factor_realized_extension Z W W₂ e l j' jj j bigRead large
  obtain ⟨y₀,yg⟩ := bigPresent
  obtain ⟨yc,ycEq⟩ := between (i C)
  let C₁ := yc
  obtainₛ a₁,inside := ⟪t ∈ y₀ | t ∈ C₁⟫ via₀ (ZF.modelsKP W₁)
  have dA : j.map a₁=A := by
    apply Z.1.eq_of_same_members
    intro y
    refine (j.full a₁ y).trans ((cut y).trans ?_).symm
    constructor
    · rintro ⟨yG,yC⟩
      obtain ⟨b,bG,rfl⟩ := (j.full y₀ y).mp (yg.symm ▸ yG)
      exact ⟨b,(inside b).mpr ⟨bG,j.mem.mp ((ycEq.trans (same C)).symm ▸ yC)⟩,rfl⟩
    · rintro ⟨b,ba,rfl⟩
      obtain ⟨bg,bc⟩ := (inside b).mp ba
      constructor
      · exact Eq.mp (congrArg (M.mem (j.map b)) yg) (j.mem.mpr bg)
      · change M.mem (j.map b) (e.map C)
        rw [← (ycEq.trans (same C))]
        exact j.mem.mpr bc
  obtain ⟨j₀,agreement⟩ := gh_larson_full_factor k j between
  have backward := gh_larson_factor_realized_extension Z V W₁ k j j₀ agreement l lr ⟨a₁,dA⟩
  exact ⟨Y,T,i p,i κ,A,same κ,OY,bound,Aab,order,(point _).mp top,good,l,lf,forward,backward⟩

#print axioms native_factor
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
