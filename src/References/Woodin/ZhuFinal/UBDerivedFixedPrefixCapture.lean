import UBDerivedActualPrefixJoin
import YesMetaZFC.Model.Forcing.Collapse.ProductGroundComparison
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E : Structure.{0}} (CW : W.Models ZFC) (ZE : E.Models ZF)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
set_option maxHeartbeats 3000000

include CW ZE in
/-- A prescribed short collapse-product prefix is extended literally to a
longer prefix, retaining all values of an actual κ-collapse extension
which already contains the prescribed short filter. The last long-block
alphabet is κ and all earlier alphabets are at most κ. -/
theorem vp_fixed_prefix_capture (j : FullMap W E)
    {ω A n l m C R P T W₀ κ α B L : W.Domain} {F H : E.Domain}
    (short : Fp_prefix_d ZW ω A n C R) (long : Fp_prefix_d ZW ω A l P T)
    (hw : W.IsOmega ω) (hl : W.mem l ω) (hm : W.mem m ω)
    (succ : W.SuccessorOf l m) (nm : ¬W.mem m n) (nl : W.MemberSubset n l)
    (fa : W.IsSetFunctionFromTo J A ω W₀) (letter : Entry_d W m κ A)
    (big : W.IsUncountableCardinal J ω κ) (low : W.mem α κ)
    (sz : W.CardinalLessOrEqual J C α)
    (bound : ∀ i a,W.mem i l→Entry_d W i a A→W.MemberSubset a κ)
    (space : Fseq_space_d J ω κ B) (LO : Cond_order_d W B L B)
    (order : ∀ p q,Entry_d W p q L↔W.mem p B∧W.mem q B∧W.MemberSubset q p)
    (large : Generic_d W B L B (fun q=>E.mem (j.map q) F))
    (small : Generic_d W C R C (fun q=>E.mem (j.map q) H))
    (hs : E.MemberSubset H (j.map C))
    (r : FullMap (extension_l W ZW B L B (fun q=>E.mem (j.map q) F)) E)
    (rground : ∀ a y,Gval_d W B L B (fun q=>E.mem (j.map q) F) a y→r.map y=j.map a)
    (hin : ∃ y,r.map y=H) :
    ∃ K,E.MemberSubset K (j.map P)∧
      (∀ p,W.mem p C→(E.mem (j.map p) H↔∃ q,E.mem (j.map q) K∧Fp_le_d J q p))∧
      ∃ (_ : Generic_d W P T P (fun q=>E.mem (j.map q) K)),
        ∃ s : FullMap (extension_l W ZW P T P (fun q=>E.mem (j.map q) K)) E,
          (∀ a y,Gval_d W P T P (fun q=>E.mem (j.map q) K) a y→s.map y=j.map a)∧
          ∀ x : (extension_l W ZW B L B (fun q=>E.mem (j.map q) F)).Domain,
              ∃ y,s.map y=r.map x := by
  let Hs := fun q : W.Domain=>E.mem (j.map q) H
  let M := extension_l W ZW C R C Hs
  let CM := preserves_zfc_l (short.order_l ZW) CW small
  let ZM := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP ZM)
  obtain ⟨b,d,D,U,J₀,V,F₀,hb,top,tail,hd,topD,pair,OP,map,graph⟩ := short.fixed_tail_l ZW long hw hl fa nl
  obtain ⟨a,ha⟩ := small.inhabited
  have bh := small.upward a b ha hb (top a (small.proper a ha).1)
  obtain ⟨k,i,align,checks,omega,card,P₀,U₀,G,fs,ord,gs,O₀,g,f,fg,keep⟩ :=
    vp_fixed_generic_absorption CW ZE j LO (short.order_l ZW) hw big low sz space order large small (fun _=>Iff.rfl) hs r rground hin
  have toM := image_cond_order_l KW ZM.1 k.map k.inj k.full (tail.order_l ZW)
  have dp : W.MemberSubset D P := fun p hp=>((tail.conditions p).mp hp).1
  obtain ⟨inj,hj⟩ := ZF.exists_inclusionInjection ZW J dp
  obtain ⟨f₀,hf₀⟩ := long.bound_l ZW hw hl ⟨big.1,ZF.exists_inclusionInjection ZW J (big.1.1.transitive ω big.2)⟩ bound
  obtain ⟨f₁,hf₁⟩ := ZF.exists_compositionInjection ZW J hj hf₀
  have szD : M.CardinalLessOrEqual I (k.map D) (k.map κ) :=
    ⟨k.map f₁,image_injection_l k.map k.inj k.full hf₁⟩
  have cert := Ft_order_d.last_certificate_l ZW long tail hw hm hl succ fa.1 letter ⟨ω,big.2⟩ nm nl ((short.conditions b).mp hb)
  have certM := cert.image_l ZW ZM k.map k.inj k.full
  have kd := k.mem.mpr hd
  have topM q (hq : M.mem q (k.map D)) : Entry_d M q (k.map d) (k.map U) := by
    obtain ⟨p,hp,rfl⟩ := (k.full D q).mp hq
    exact (image_entry_iff_l k.map k.inj k.full (KP.exists_pair KW) ZM.1 p d U).mp (topD p hp)
  obtain ⟨G',gsub,gen,s,sg,keep'⟩ := vp_actual_collapse_retarget CM ZE i omega card fs O₀ ord g f fg toM kd topM szD (certM.collapse_l ZM toM kd (fun eq=>KP.mem_irrefl_d KW D (k.inj eq ▸ hd)))
  obtain ⟨K,sub,read,hgen,h,hg,keep''⟩ := vp_actual_prefix_join ZW ZE j short long hw hl fa (d:=d) hb top tail pair OP map graph small bh k (checks b bh) i align gen s sg
  refine ⟨K,sub,read,hgen,h,hg,?_⟩
  intro x
  obtain ⟨y,eq⟩ := keep x
  obtain ⟨z,eq'⟩ := keep' y
  obtain ⟨v,eq''⟩ := keep'' z
  exact ⟨v,eq''.trans (eq'.trans eq)⟩

#print axioms vp_fixed_prefix_capture
end UltimateL.HODSeat.RelativeDegree.Vopenka
