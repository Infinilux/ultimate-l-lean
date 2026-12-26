import ColumnCollapseEnvelope
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W M : Structure.{0}} (AC : W.Models ZFC) (Z : M.Models ZF)
local_alias "T" => ZFC.models_zf_l AC
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate ProductFilterLeft / productFilterLeft_m (H p) in M :=
  ⟪∃ c ∈ H,∃ q,kpair0_sat_l(c,p,q)⟫
set_predicate ProductFilterRight / productFilterRight_m (H q) in M :=
  ⟪∃ c ∈ H,∃ p,kpair0_sat_l(c,p,q)⟫

include AC Z in
theorem countable_collapse_product (e : FullMap W M)
    {w γ : W.Domain} {v R : M.Domain}
    (hw : W.IsOmega w) (real : Baire_d J v R) (ad : AD_d J) (dc : Dc_d J v)
    (ct : M.CardinalLessOrEqual J (e.map γ) v) :
    ∃ P L C B H F G,
      Fseq_space_d I w γ P ∧ Cond_order_d W P L P ∧
      (∀ p q,Rd_entry_d p q L ↔ W.mem p P ∧ W.mem q P ∧ W.MemberSubset q p) ∧
      Prod_d T P L P L C B ∧
      M.MemberSubset F (e.map P) ∧ M.MemberSubset G (e.map P) ∧
      Generic_d W P L P (fun p=>M.mem (e.map p) F) ∧
      Generic_d W P L P (fun p=>M.mem (e.map p) G) ∧
      Generic_d W C B C (fun c=>M.mem (e.map c) H) ∧
      Generic_d W C B C (fun c=>∃ p q,M.mem (e.map p) F ∧ M.mem (e.map q) G ∧ KPair_d W c p q) := by
  obtain ⟨P,space⟩ := ZF.fseq_space_exists_l I T hw γ
  obtain ⟨L,order,O,_⟩ := subset_order_l W T P
  obtain ⟨C,B,prod,CO⟩ := product_order_l T O O
  obtain ⟨o,oe,ow⟩ := hw.1.1
  have op : W.mem o P := (space o).mpr ⟨o,ow,ds_empty_fun_l I oe⟩
  obtain ⟨p,pp⟩ := I.total o o
  have pC := (prod.pair p).mpr ⟨o,op,o,op,pp⟩
  have wv := (image_omega_kp_l e.map e.inj e.full T (ZF.modelsKP Z) hw).eq_l Z.1 real.1
  have space' := image_fseq_l T Z e.map e.inj e.full hw (image_omega_kp_l e.map e.inj e.full T (ZF.modelsKP Z) hw) space
  have pc := ZF.countable_fseq_l J Z real.1 ct (wv ▸ space')
  have cc := ZF.countable_product_l J Z real.1 pc pc (image_product_l (hEM:=T.1) (hPM:=KP.exists_pair (ZF.modelsKP T))
    (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full prod.pair)
  obtain ⟨f,ff,fo⟩ := countable_nonempty_enum Z cc ⟨e.map p,e.mem.mpr pC⟩
  obtain ⟨H,hH,pH,gen⟩ := generic_of_relative_countable_poset AC Z e real ad dc CO pC ff fo
  obtain ⟨left,right,both⟩ := product_generic_factors T O O prod gen
  let P0 := e.map P
  obtainₛ F,fr := ⟪p ∈ P0 | ProductFilterLeft(H,p)⟫
  obtainₛ G,gr := ⟪q ∈ P0 | ProductFilterRight(H,q)⟫
  have fl p : M.mem (e.map p) F ↔ LeftGeneric (fun c=>M.mem (e.map c) H) p := by
    constructor
    · rintro pf
      obtain ⟨_,c,ch,q,pq⟩ := (fr (e.map p)).mp pf
      obtain ⟨c',cC,rfl⟩ := (e.full C c).mp (hH c ch)
      obtain ⟨p',q',p'q',pe,qe⟩ := image_kpair_pull_l (ZF.modelsKP T) Z.1 e.map e.inj e.full pq
      have eq := e.inj pe
      subst p'
      exact ⟨q',c',ch,p'q'⟩
    · rintro ⟨q,c,ch,cp⟩
      exact (fr (e.map p)).mpr ⟨e.mem.mpr (left.proper p ⟨q,c,ch,cp⟩).1,e.map c,ch,e.map q,image_kpair_l e.map e.full cp⟩
  have gl q : M.mem (e.map q) G ↔ RightGeneric (fun c=>M.mem (e.map c) H) q := by
    constructor
    · rintro qg
      obtain ⟨_,c,ch,p,pq⟩ := (gr (e.map q)).mp qg
      obtain ⟨c',cC,rfl⟩ := (e.full C c).mp (hH c ch)
      obtain ⟨p',q',p'q',pe,qe⟩ := image_kpair_pull_l (ZF.modelsKP T) Z.1 e.map e.inj e.full pq
      have eq := e.inj qe
      subst q'
      exact ⟨p',c',ch,p'q'⟩
    · rintro ⟨p,c,ch,cp⟩
      exact (gr (e.map q)).mpr ⟨e.mem.mpr (right.proper q ⟨p,c,ch,cp⟩).1,e.map c,ch,e.map p,image_kpair_l e.map e.full cp⟩
  have fe := funext fun p=>propext (fl p)
  have ge := funext fun q=>propext (gl q)
  have be : (fun c : W.Domain=>M.mem (e.map c) H) = (fun c=>∃ p q,M.mem (e.map p) F ∧ M.mem (e.map q) G ∧ KPair_d W c p q) := funext fun c=>propext ((both c).trans ⟨fun ⟨p,q,pl,qr,cp⟩=>⟨p,q,(fl p).mpr pl,(gl q).mpr qr,cp⟩,
    fun ⟨p,q,pf,qg,cp⟩=>⟨p,q,(fl p).mp pf,(gl q).mp qg,cp⟩⟩)
  exact ⟨P,L,C,B,H,F,G,space,O,order,prod,fun p pf=>((fr p).mp pf).1,fun q qg=>((gr q).mp qg).1,
    fe.symm ▸ left,ge.symm ▸ right,gen,be ▸ gen⟩

#print axioms countable_collapse_product
end UltimateL.RouteCol
