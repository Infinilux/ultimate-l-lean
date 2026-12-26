import UBDerivedGroundGeneric
import UBPointedZFEnvelope
import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {W E : Structure.{0}} (CW : W.Models ZFC) (ZE : E.Models ZF)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
set_option maxHeartbeats 3000000

include CW ZE in
/-- Actual absorption of one small forcing followed by one collapse
generic already present in the common ambient extension. The
canonical absorbed collapse filter itself is realized as a set in
that extension, fixing all original ground check values and
containing every member of the first small quotient's actual image. -/
theorem vp_actual_pair_collapse (j : FullMap W E)
    {ω κ Q T b P L : W.Domain} {H : W.Domain→Prop}
    (O : Cond_order_d W Q T Q) (small : Generic_d W Q T Q H)
    (hb : H b) (top : ∀q,W.mem q Q→Entry_d W q b T)
    (hw : W.IsOmega ω) (big : W.IsUncountableCardinal J ω κ)
    (size : W.CardinalLessOrEqual J Q κ)
    (space : Fseq_space_d J ω κ P) (LO : Cond_order_d W P L P)
    (order : ∀ p q,Entry_d W p q L↔W.mem p P∧W.mem q P∧W.MemberSubset q p)
    (k : FullMap W (extension_l W ZW Q T Q H))
    (checks : ∀ a t,Check_d W b a t→Qval_d W Q T Q H t (k.map a))
    (i : FullMap (extension_l W ZW Q T Q H) E)
    (ground : ∀ a,i.map (k.map a)=j.map a)
    {G : E.Domain}
    (gsub : E.MemberSubset G (j.map P))
    (generic : Generic_d (extension_l W ZW Q T Q H) (k.map P) (k.map L) (k.map P)
      (fun q=>E.mem (i.map q) G)) :
    ∃ F,E.MemberSubset F (j.map P)∧
      ∃ _gen : Generic_d W P L P (fun q=>E.mem (j.map q) F),
      ∃ r : FullMap (extension_l W ZW P L P (fun q=>E.mem (j.map q) F)) E,
        (∀ a y,Gval_d W P L P (fun q=>E.mem (j.map q) F) a y→r.map y=j.map a)∧
        ∀ x : (extension_l W ZW Q T Q H).Domain,∃ y,r.map y=i.map x := by
  let A := extension_l W ZW Q T Q H
  let ZA := preserves_zf_l O ZW small
  let K := fun q : A.Domain=>E.mem (i.map q) G
  have tailO := image_cond_order_l KW ZA.1 k.map k.inj k.full LO
  have sub' : E.MemberSubset G (i.map (k.map P)) := ground P |>.symm ▸ gsub
  obtain ⟨p₀,hp₀⟩ := generic.inhabited
  obtain ⟨k₂,ck₂,kf₂,ki₂⟩ := check_map_l tailO ZA generic hp₀
  obtain ⟨r₂,law₂⟩ := actual_generic_full_map ZA ZE i tailO sub' generic
  have align a : r₂.map (k₂ a)=i.map a := by
    obtain ⟨t,ck,_,_⟩ := zf_check_l A ZA (generic.proper p₀ hp₀).1 a
    exact checked_name_matches_ground_anchor ZE ZA i tailO sub' generic hp₀ r₂ law₂ ck (ck₂ a t ck)
  let B := extension_l A ZA (k.map P) (k.map L) (k.map P) K
  obtain ⟨F,Fg,iso⟩ := fseq_pair_absorption_l CW O LO hw big size space order top small hb k.map checks
    (fun _ _ _ _=>Iff.rfl) tailO generic
  let C := extension_l W ZW P L P F
  obtain ⟨m,mm,mi,ms,mground⟩ := iso
  have mfull a y : B.mem y (m a) ↔ ∃ z,C.mem z a ∧ m z=y := by
    obtain ⟨z,rfl⟩ := ms y
    exact (mm z a).symm.trans ⟨fun h=>⟨z,h,rfl⟩,fun ⟨t,h,eq⟩=>mi eq ▸ h⟩
  let u : FullMap C B := ⟨m,mi,mfull⟩
  let r : FullMap C E := ⟨r₂.map ∘ u.map,r₂.inj.comp u.inj,fun a y=>⟨fun h=>by
    obtain ⟨z,hz,rfl⟩ := (r₂.full (u.map a) y).mp h
    obtain ⟨t,ta,rfl⟩ := (u.full a z).mp hz
    exact ⟨t,ta,rfl⟩,
    fun ⟨z,za,eq⟩=>eq ▸ (r₂.full (u.map a) _).mpr ⟨u.map z,u.mem.mpr za,rfl⟩⟩⟩
  obtain ⟨a₀,aF⟩ := Fg.inhabited
  obtain ⟨km,kcheck,kfull,kinj⟩ := check_map_l LO ZW Fg aF
  have rground a (y : C.Domain) (ay : Gval_d W P L P F a y) : r.map y=j.map a := by
    have ay' := (mground a y).mp ay
    have va := (gval_check_map_l tailO ZA generic hp₀ k₂ ck₂ (k.map a) (m y)).mp ay'
    exact (congrArg r₂.map va.symm).trans ((align _).trans (ground _))
  have fix' a : r.map (km a)=j.map a :=
    rground a (km a) ((gval_check_map_l LO ZW Fg aF km kcheck a (km a)).mpr rfl)
  obtain ⟨Fc,fr,_⟩ := Fg.value_set_l ZW LO km (fun a=>
    (gval_check_map_l LO ZW Fg aF km kcheck a (km a)).mpr rfl)
  let F' := r.map Fc
  have group q : E.mem (j.map q) F'↔F q := by
    rw [←fix' q]
    exact r.mem.trans ⟨fun h=>by obtain ⟨p,hp,eq⟩ := (fr (km q)).mp h; exact kinj eq ▸ hp,
      fun h=> (fr (km q)).mpr ⟨q,h,rfl⟩⟩
  have eqF : (fun q=>E.mem (j.map q) F')=F :=
    funext fun q=>propext (group q)
  have sub : E.MemberSubset F' (j.map P) := by
    intro x h
    obtain ⟨y,yF,rfl⟩ := (r.full Fc x).mp h
    obtain ⟨q,qF,rfl⟩ := (fr y).mp yF
    exact (fix' q).symm ▸ j.mem.mpr (Fg.proper q qF).1
  refine ⟨F',sub,?_⟩
  rw [eqF]
  refine ⟨Fg,r,rground,?_⟩
  intro x
  obtain ⟨y,yx⟩ := ms (k₂ x)
  exact ⟨y,(congrArg r₂.map yx).trans (align x)⟩

#print axioms vp_actual_pair_collapse
end UltimateL.HODSeat.RelativeDegree.Vopenka
