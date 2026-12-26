import UBDerivedWoodinRankPreserve
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W A : Structure.{0}} (ZW : W.Models ZF) (ZA : A.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "KA" => ZF.modelsKP ZA
local_alias "J" => kp_pair_l KW
local_alias "I" => kp_pair_l KA
set_option maxHeartbeats 2800000

omit ZW ZA in
theorem vp_preserved_power (k : FullMap W A) {X P : W.Domain}
    (pow : W.IsPowerSetOf P X)
    (preserve : ∀ Y,A.MemberSubset Y (k.map X)→∃ Y₀,W.MemberSubset Y₀ X∧k.map Y₀=Y) :
    A.IsPowerSetOf (k.map P) (k.map X) := by
  intro x
  constructor
  · intro h
    obtain ⟨a,ap,rfl⟩ := (k.full P x).mp h
    exact (image_subset_iff_l k.map k.inj k.full).mpr ((pow a).mp ap)
  · intro sub
    obtain ⟨a,as,rfl⟩ := preserve x sub
    exact k.mem.mpr ((pow a).mpr as)

include ZW ZA in
theorem vp_rank_preserved_inaccessible (k : FullMap W A) {w δ X : W.Domain}
    (above : W.mem w δ) (reg : W.IsRegularCardinal J δ)
    (strong : W.IsStrongLimitCardinal J δ) (rank : V_d J δ X)
    (preserve : ∀ Y,A.MemberSubset Y (k.map X)→∃ Y₀,W.MemberSubset Y₀ X∧k.map Y₀=Y) :
    A.IsRegularCardinal I (k.map δ)∧A.IsStrongLimitCardinal I (k.map δ) := by
  obtain ⟨δ',succ⟩ := KP.exists_successor KW δ
  have od := KP.successor_isOrdinal KW reg.isCardinal.1 succ
  obtain ⟨Y,ry⟩ := ZF.v_exists_l J ZW od
  have px := ZF.v_successor_l J ZW rank ry succ
  have rx' := vp_preserved_rank ZW ZA k rank rank (fun _ h=>h) preserve
  have od' := (KP.kp_ord_image_l KW KA k.map k.inj k.full).mp od
  obtain ⟨Y',ry'⟩ := ZF.v_exists_l I ZA od'
  have succ' := image_successor_l (hEN:=ZA.1) k.map k.inj k.full ZW.1 succ
  have px' := ZF.v_successor_l I ZA rx' ry' succ'
  have pp' := vp_preserved_power k px preserve
  have eq : Y'=k.map Y := ZA.1.eq_of_same_members _ _ fun x=>(px' x).trans (pp' x).symm
  have old := sc_v_inaccessible_l ZW ry (ZF.v_ordinal_mem_l J ZW ry succ.predecessor_mem) above reg strong
  obtain ⟨wy,dy,sat⟩ := old
  let N := rt_model_l Y ⟨⟨w,wy⟩⟩
  let M := rt_model_l (k.map Y) ⟨⟨k.map w,k.mem.mpr wy⟩⟩
  let e : N.Domain→M.Domain := fun a=>⟨k.map a.val,k.mem.mpr a.property⟩
  have onto : Function.Surjective e := fun b=>by
    obtain ⟨a,ay,ae⟩ := (k.full Y b.val).mp b.property
    exact ⟨⟨a,ay⟩,Subtype.ext ae⟩
  let ρ : Env N 2 := ⟨Fin.cases ⟨δ,dy⟩ (fun _=>⟨w,wy⟩),fun _=>⟨w,wy⟩⟩
  have moved := (formula_image_l e onto (fun a b=>k.mem.symm) (sc_inaccessible_m (.bound 1) .newest) ρ).mp sat
  have same : Sc_inaccessible_d (k.map w) (k.map Y) (k.map δ) := by
    refine ⟨k.mem.mpr wy,k.mem.mpr dy,?_⟩
    exact (Formula.closed_env_l _ (sc_inaccessible_m_freeClosed _ _ rfl rfl) (η:=_) (by
      funext i
      exact Fin.cases rfl (fun _=>rfl) i)).mp moved
  exact (sc_v_inaccessible_read_l ZA (eq ▸ ry') same).2

include ZW ZA in
theorem vp_preserved_spred_emb (k : FullMap W A) {w X B Y C j : W.Domain}
    (hw : W.IsOmega w) (hwo : A.IsOmega (k.map w))
    (h : Spred_emb_d J w X B Y C j) :
    Spred_emb_d I (k.map w) (k.map X) (k.map B) (k.map Y) (k.map C) (k.map j) := by
  obtain ⟨a,R,b,S,left,right,map⟩ := h
  exact ⟨k.map a,k.map R,k.map b,k.map S,
    image_spred_l k.map k.inj k.full KW KA left,
    image_spred_l k.map k.inj k.full KW KA right,
    image_smap_l k.map k.inj k.full ZW ZA hw hwo left.1 right.1 map⟩

include ZW ZA in
/-- An actual local Woodin is preserved by literal preservation of
all subsets of an ordinal coding the whole local V_delta. This transfers
the original native Woodin witnesses, not inferred external strength. -/
theorem vp_preserved_woodin (k : FullMap W A) {δ X a f : W.Domain}
    (rank : V_d J δ X) (inj : W.IsSetInjectionFromTo J f X a)
    (preserve : ∀ B,A.MemberSubset B (k.map a)→∃ B₀,W.MemberSubset B₀ a∧k.map B₀=B)
    (woodin : Woodin_d J δ) : Woodin_d I (k.map δ) := by
  have sub := fun Y ys=>vp_preserved_carrier_subsets ZW ZA k inj preserve (Y:=Y) ys
  obtain ⟨w,X₀,hw,above,reg,strong,rX,all⟩ := woodin
  have eqX := ZF.v_unique_l J ZW rX rank
  subst X₀
  have hwo : A.IsOmega (k.map w) := image_omega_l (hEN:=ZA.1) k.map k.inj k.full ZW
    (fun _=>KP.mem_minimal_exists_d KA) hw (fun T=>KP.difference_exists_d KA T (k.map w))
  obtain ⟨reg',strong'⟩ := vp_rank_preserved_inaccessible ZW ZA k above reg strong rank sub
  have rX' := vp_preserved_rank ZW ZA k rank rank (fun _ h=>h) sub
  refine ⟨k.map w,k.map X,hwo,k.mem.mpr above,reg',strong',rX',?_⟩
  intro B bs
  obtain ⟨B₀,bsub,rfl⟩ := sub B bs
  obtain ⟨κ,κδ,str⟩ := all B₀ bsub
  refine ⟨k.map κ,k.mem.mpr κδ,?_⟩
  intro ν νδ
  obtain ⟨ν₀,νδ₀,rfl⟩ := (k.full δ ν).mp νδ
  obtain ⟨Y,C,j,V,h,yt,yx,dy,vr,vy,pred,crit,νh,agree⟩ := str ν₀ νδ₀
  have en x y := image_entry_iff_l k.map k.inj k.full (KP.exists_pair KW) ZA.1 x y j
  refine ⟨k.map Y,k.map C,k.map j,k.map V,k.map h,image_transitive_l k.map k.full yt,
    (image_subset_iff_l k.map k.inj k.full).mpr yx,
    (image_subset_iff_l k.map k.inj k.full).mpr dy,
    vp_preserved_rank ZW ZA k rank vr (reg.isCardinal.1.transitive.memberSubset νδ₀) sub,
    (image_subset_iff_l k.map k.inj k.full).mpr vy,
    vp_preserved_spred_emb ZW ZA k hw hwo pred,
    ⟨(KP.kp_ord_image_l KW KA k.map k.inj k.full).mp crit.ordinal,k.mem.mpr crit.source,
      (KP.kp_ord_image_l KW KA k.map k.inj k.full).mp crit.ordinal_image,(en κ h).mp crit.image,
      fun eq=>crit.moved (k.inj eq),?_⟩,k.mem.mpr νh,?_⟩
  · intro v vk
    obtain ⟨v₀,vk₀,rfl⟩ := (k.full κ v).mp vk
    exact (en v₀ v₀).mp (crit.fixed v₀ vk₀)
  · intro v vv
    obtain ⟨v₀,vv₀,rfl⟩ := (k.full V v).mp vv
    exact k.mem.trans ((agree v₀ vv₀).trans k.mem.symm)

#print axioms vp_preserved_power
#print axioms vp_rank_preserved_inaccessible
#print axioms vp_preserved_spred_emb
#print axioms vp_preserved_woodin
end UltimateL.HODSeat.RelativeDegree.Vopenka
