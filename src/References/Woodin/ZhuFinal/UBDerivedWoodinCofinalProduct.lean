import UBDerivedWoodinClockBranch
import UBDerivedPrefixRealCapture
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
set_option maxHeartbeats 3300000

include CW in
/-- Given the genuine countable clock sequence and true Woodins
cofinal below the same internal ordinal, choose the actual increasing
Woodin sequence in the SAME model and its native collapse product. -/
theorem vp_actual_cofinal_woodin_product {w lam B : W.Domain}
    (hw:W.IsOmega w) (ol:W.IsOrdinal lam)
    (bf:W.IsSetFunctionFromTo J B w lam)
    (cofinal:∀a,W.mem a lam→∃ i b,Rd_entry_d i b B∧W.mem a b)
    (woodins:∀a,W.mem a lam→∃ δ,W.mem δ lam∧W.mem a δ∧Woodin_d J δ) :
    ∃ A A₀ P L,W.IsSetFunctionFromTo J A w A₀∧Fp_product_d ZW w A P L∧
      (∀i δ,Rd_entry_d i δ A→W.mem δ lam∧Woodin_d J δ)∧
      (∀i j κ δ,W.mem i j→Rd_entry_d i κ A→Rd_entry_d j δ A→W.mem κ δ)∧
      (∀a,W.mem a lam→∀n,W.mem n w→∃m δ,W.mem m w∧W.mem n m∧Rd_entry_d m δ A∧W.mem a δ) := by
  let ρ : Env W 2 := ⟨fun i=>[lam,B].get i,fun _=>lam⟩
  let V : BinarySchema 2 := ⟨closedₛ .conj (.mem .newest (.bound 2))
    (.conj (woodin_m (𝒞:=kpair_convention_l) .newest)
      (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (.mem .newest (.bound 1)))))⟩
  let φ : UnarySchema 4 := ⟨closedₛ .mem (.bound 1) .newest⟩
  have read i δ : V.denote ρ i δ↔W.mem δ lam∧Woodin_d J δ∧
      ∃ b,Rd_entry_d i b B∧W.mem b δ := by
    simp only [V,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      woodin_sat_l J ZW.1,Formula.satisfies_exists_iff,rd_entry0_sat_l ZW.1]; rfl
  have nextabove i x (iw:W.mem i w) (xl:W.mem x lam) :
      ∃ δ,V.denote ρ i δ∧W.mem x δ := by
    obtain ⟨b,bl,ib⟩ := bf.2.2 i iw
    obtain ⟨a,al,xa,ba⟩ : ∃ a,W.mem a lam∧W.MemberSubset x a∧W.MemberSubset b a := by
      rcases KP.ordinal_trichotomy_l KW (ol.mem xl) (ol.mem bl) with eq|lt|gt
      · exact ⟨x,xl,fun _ h=>h,eq ▸ fun _ h=>h⟩
      · exact ⟨b,bl,(ol.mem bl).transitive.memberSubset lt,fun _ h=>h⟩
      · exact ⟨x,xl,fun _ h=>h,(ol.mem xl).transitive.memberSubset gt⟩
    obtain ⟨δ,dl,ad,wd⟩ := woodins a al
    have below u (ul:W.mem u lam) (ua:W.MemberSubset u a) : W.mem u δ := by
      rcases KP.ordinal_trichotomy_l KW (ol.mem ul) (ol.mem al) with eq|lt|gt
      · exact eq.symm ▸ ad
      · exact (ol.mem dl).transitive a ad u lt
      · exact (KP.mem_irrefl_d KW a (ua a gt)).elim
    exact ⟨δ,(read i δ).mpr ⟨dl,wd,b,ib,below b bl ba⟩,below x xl xa⟩
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨b,bl,ib⟩ := bf.2.2 o ow
  obtain ⟨δ,dvalid,_⟩ := nextabove o b ow bl
  obtain ⟨A₀,A,af,_,av,chain⟩ := ZFC.class_indexed_choice_l J CW V φ ρ hw oe dvalid
    (fun i j x iw succ v=>by
      obtain ⟨j₀,s0,jw⟩ := hw.1.2 i iw
      have eq := succ.eq ZW.1 s0
      obtain ⟨y,yv,xy⟩ := nextabove j x (eq.symm ▸ jw) ((read i x).mp v).1
      exact ⟨y,yv,xy⟩)
  have vals i δ (iδ:Rd_entry_d i δ A) := (read i δ).mp (av i δ iδ)
  let relation : BinarySchema 0 := ⟨closedₛ .mem (.bound 1) .newest⟩
  let η : Env W 0 := ⟨Fin.elim0,fun _=>w⟩
  -- use the exact range rather than the bounding set from class choice
  obtain ⟨X,xr⟩ := ZF.exists_range_of_setFunction ZW J af.1 af.2.1
  have af' : W.IsSetFunctionFromTo J A w X := ⟨af.1,af.2.1,fun i iw=>by
    obtain ⟨v,_,iv⟩ := af.2.2 i iw
    exact ⟨v,(xr v).mpr ⟨i,iv⟩,iv⟩⟩
  have ordinal y (yx:W.mem y X) : W.IsOrdinal y := by
    obtain ⟨i,iy⟩ := (xr y).mp yx
    exact ol.mem (vals i y iy).1
  have inc := ZF.rel_chain_l J ZW relation η hw af'
    (fun x y z _ _ hz xy yz=>(ordinal z hz).transitive y yz x xy)
    (fun i j x y succ ix jy=>chain i j x y succ ix jy)
  obtain ⟨P,L,prod⟩ := fp_product_l ZW hw af'
  refine ⟨A,X,P,L,af',prod,fun i δ iδ=>⟨(vals i δ iδ).1,(vals i δ iδ).2.1⟩,inc,?_⟩
  intro a al n nw
  obtain ⟨x,_,nx⟩ := af'.2.2 n nw
  have xl := (vals n x nx).1
  obtain ⟨b,bl,ab,xb⟩ : ∃ b,W.mem b lam∧W.MemberSubset a b∧W.MemberSubset x b := by
    rcases KP.ordinal_trichotomy_l KW (ol.mem al) (ol.mem xl) with eq|lt|gt
    · exact ⟨a,al,fun _ h=>h,eq ▸ fun _ h=>h⟩
    · exact ⟨x,xl,(ol.mem xl).transitive.memberSubset lt,fun _ h=>h⟩
    · exact ⟨a,al,fun _ h=>h,(ol.mem al).transitive.memberSubset gt⟩
  obtain ⟨m,k,mk,bk⟩ := cofinal b bl
  have mw := bf.input_mem_of_pairMember mk
  obtain ⟨y,_,my⟩ := af'.2.2 m mw
  obtain ⟨k',mk',ky⟩ := (vals m y my).2.2
  obtain rfl := bf.1.2 m k k' mk mk'
  have yl := (vals m y my).1
  have by' : W.mem b y := (ol.mem yl).transitive k ky b bk
  have below u (ul:W.mem u lam) (ub:W.MemberSubset u b) : W.mem u y := by
    rcases KP.ordinal_trichotomy_l KW (ol.mem ul) (ol.mem bl) with eq|lt|gt
    · exact eq.symm ▸ by'
    · exact (ol.mem yl).transitive b by' u lt
    · exact (KP.mem_irrefl_d KW b (ub b gt)).elim
  have xy := below x xl xb
  have nm : W.mem n m := by
    rcases KP.ordinal_trichotomy_l KW ((hw.isOrdinal KW).mem nw) ((hw.isOrdinal KW).mem mw) with eq|lt|gt
    · have same := af'.1.2 n x y nx (eq.symm ▸ my)
      exact (KP.mem_irrefl_d KW x (same.symm ▸ xy)).elim
    · exact lt
    · have yx := inc m n y x gt my nx
      exact (KP.mem_irrefl_d KW y ((ol.mem yl).transitive x xy y yx)).elim
  exact ⟨m,y,mw,nm,my,below a al ab⟩

#print axioms vp_actual_cofinal_woodin_product
end UltimateL.HODSeat.RelativeDegree.Vopenka
