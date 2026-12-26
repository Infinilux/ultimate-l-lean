import ColumnMathiasBranch
import ColumnCountablePosetGeneric
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M W : Structure.{0}} (Z : M.Models ZF) (T : W.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "L" => kp_pair_l (ZF.modelsKP T)

include Z in
theorem countable_nonempty_enum {w A : M.Domain} (ct : M.CardinalLessOrEqual J A w)
    (ne : ∃ x,M.mem x A) : ∃ f,M.IsSetFunctionFromTo J f w A ∧ M.IsSetSurjectiveOnto J f w A := by
  obtain ⟨g,gi⟩ := ct
  obtain ⟨x,xa⟩ := ne
  obtainₛ (point) f,ff,fr := ⟪i ∈ w ↦ a ∈ A | rd_entry0_sat_l(a,i,g) ∨
    ((∀ z ∈ A,¬ rd_entry0_sat_l(z,i,g)) ∧ a=x)⟫ using J
  case value =>
    intro i iw
    by_cases hit : ∃ a,M.mem a A ∧ Rd_entry_d a i g
    · obtain ⟨a,aa,ai⟩ := hit
      exact ⟨a,aa,.inl ai,fun z hz=>hz.elim (fun zi=>gi.2 a z i ai zi) (fun no=>(no.1 a aa ai).elim)⟩
    · exact ⟨x,xa,.inr ⟨fun a aa ai=>hit ⟨a,aa,ai⟩,rfl⟩,
      fun z hz=>hz.elim (fun zi=>(hit ⟨z,gi.1.input_mem_of_pairMember zi,zi⟩).elim) (fun h=>h.2.symm)⟩
  exact ⟨f,ff,fun a aa=>by obtain ⟨i,iw,ai⟩ := gi.1.2.2 a aa; exact ⟨i,iw,(fr i a).mpr ⟨iw,.inl ai⟩⟩⟩

set_predicate ConditionSetCode / conditionSetCode_m (p B F Y o s) in M :=
  ⟪∃ t C,kpair0_sat_l(p,t,C) ∧ ∀ z,z ∈ B ↔ z ∈ Y ∧
      (kpair0_sat_l(z,o,t) ∨ ∃ x ∈ C,kpair0_sat_l(z,s,x))⟫

include Z in
theorem condition_code_unique {p B D F Y o s : M.Domain}
    (one : ConditionSetCode (M:=M) p B F Y o s) (two : ConditionSetCode (M:=M) p D F Y o s) : B=D := by
  obtain ⟨t,C,pair,br⟩ := one
  obtain ⟨t',C',pair',dr⟩ := two
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  exact Z.1.eq_of_same_members B D (fun z=>(br z).trans (dr z).symm)

include Z in
theorem condition_code_injective {p q B F Y w o s : M.Domain}
    (prod : M.IsCartesianProduct J Y w F) (ow : M.mem o w) (sw : M.mem s w) (ne : o≠s)
    (hp : ∀ t C,KPair_d M p t C → M.mem t F ∧ M.MemberSubset C F)
    (hq : ∀ t C,KPair_d M q t C → M.mem t F ∧ M.MemberSubset C F)
    (one : ConditionSetCode (M:=M) p B F Y o s) (two : ConditionSetCode (M:=M) q B F Y o s) : p=q := by
  obtain ⟨t,C,pt,br⟩ := one
  obtain ⟨u,D,qu,dr⟩ := two
  obtain ⟨z,zt⟩ := J.total o t
  have zb := (br z).mpr ⟨(prod z).mpr ⟨o,ow,t,(hp t C pt).1,zt⟩,.inl zt⟩
  have tu : t=u := (((dr z).mp zb).2).elim (fun h=>(kpair_injective_l M zt h).2)
    (fun ⟨x,_,h⟩=>(ne (kpair_injective_l M zt h).1).elim)
  have CD : C=D := Z.1.eq_of_same_members C D (fun x=>by
    obtain ⟨z,zx⟩ := J.total s x
    constructor
    · intro xc
      have zb := (br z).mpr ⟨(prod z).mpr ⟨s,sw,x,(hp t C pt).2 x xc,zx⟩,.inr ⟨x,xc,zx⟩⟩
      rcases ((dr z).mp zb).2 with zu|⟨u,ud,zu⟩
      · exact (ne (kpair_injective_l M zu zx).1).elim
      · exact (kpair_injective_l M zu zx).2 ▸ ud
    · intro xd
      have zb := (dr z).mpr ⟨(prod z).mpr ⟨s,sw,x,(hq u D qu).2 x xd,zx⟩,.inr ⟨x,xd,zx⟩⟩
      rcases ((br z).mp zb).2 with zt|⟨v,vc,zv⟩
      · exact (ne (kpair_injective_l M zt zx).1).elim
      · exact (kpair_injective_l M zv zx).2 ▸ vc)
  exact kpair_unique_l M Z.1 pt (tu.symm ▸ CD.symm ▸ qu)

include Z in
theorem pair_tree_family_countable {w R P F α eP : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ct : M.CardinalLessOrEqual J F w)
    (ord : M.IsOrdinal α) (enum : M.IsSetFunctionFromTo J eP α P) (onto : M.IsSetSurjectiveOnto J eP α P)
    (inh : ∃ p,M.mem p P)
    (shape : ∀ p,M.mem p P → ∃ t C,KPair_d M p t C ∧ M.mem t F ∧ M.MemberSubset C F) :
    ∃ g,M.IsSetFunctionFromTo J g w P ∧ M.IsSetSurjectiveOnto J g w P := by
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtain ⟨s,ss,sw⟩ := real.1.1.2 o ow
  have ne : o≠s := fun eq=>oe o (eq.symm ▸ ss.predecessor_mem)
  obtain ⟨Y,prod⟩ := ZF.exists_cartesianProduct Z J w F
  obtain ⟨p,pP⟩ := inh
  obtain ⟨t,C,pt,tf,cf⟩ := shape p pP
  obtain ⟨z,pz⟩ := J.total o t
  obtain ⟨g,gf,go⟩ := countable_nonempty_enum Z
    (ZF.countable_product_l J Z real.1 (ZF.exists_inclusionInjection Z J (fun _ h=>h)) ct prod)
    ⟨z,(prod z).mpr ⟨o,ow,t,tf,pz⟩⟩
  obtainₛ B,br,F',Ff,Fr := ⟪p ∈ P ↦ B | ConditionSetCode(p,B,F,Y,o,s)⟫ using J
  case total =>
    intro p pP
    obtain ⟨t,C,pt,tf,cf⟩ := shape p pP
    obtainₛ B,br := ⟪z ∈ Y | kpair0_sat_l(z,o,t) ∨ ∃ x ∈ C,kpair0_sat_l(z,s,x)⟫
    exact ⟨B,t,C,pt,br⟩
  case unique =>
    intro p pP B D pb pd
    exact condition_code_unique Z pb pd
  have read p (pP : M.mem p P) t C (pt : KPair_d M p t C) :
      M.mem t F ∧ M.MemberSubset C F := by
    obtain ⟨t',C',pt',tf,cf⟩ := shape p pP
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pt pt'
    exact ⟨tf,cf⟩
  have inj : M.IsSetInjectionFromTo J F' P B := by
    refine ⟨Ff,fun p q B' pb qb=>?_⟩
    exact condition_code_injective Z prod ow sw ne
      (read p (Ff.input_mem_of_pairMember pb)) (read q (Ff.input_mem_of_pairMember qb))
      ((Fr p B').mp pb).2 ((Fr q B').mp qb).2
  obtain ⟨G,Gf,Gr⟩ := ZF.fseq_compose_l J Z Ff enum
  have Gonto : M.IsSetSurjectiveOnto J G α B := by
    intro b bB
    obtain ⟨p,pP,pb⟩ := (br b).mp bB
    obtain ⟨i,ia,ip⟩ := onto p pP
    exact ⟨i,ia,(Gr.2 i b).mpr ⟨p,ip,(Fr p b).mpr ⟨pP,pb⟩⟩⟩
  have subset b (bB : M.mem b B) : M.MemberSubset b Y := by
    obtain ⟨p,pP,t,C,pt,read⟩ := (br b).mp bB
    exact fun z zb=>((read z).mp zb).1
  obtain ⟨b,bB,pb⟩ := Ff.2.2 p pP
  obtain ⟨h,hf,ho⟩ := ordinal_enumerated_subsets_countable Z real ad dc gf go ord Gf Gonto subset ⟨b,bB⟩
  obtainₛ (point) f,ff,fr := ⟪i ∈ w ↦ p ∈ P | ∃ b ∈ B,rd_entry0_sat_l(i,b,h) ∧ rd_entry0_sat_l(p,b,F')⟫ using J
  case value =>
    intro i iw
    obtain ⟨b,bB,ib⟩ := (fn0_function_l K hf).2.2 i iw
    obtain ⟨p,pP,pb⟩ := (br b).mp bB
    refine ⟨p,pP,⟨b,bB,ib,(Fr p b).mpr ⟨pP,pb⟩⟩,?_⟩
    rintro q ⟨b',bb',ib',qb'⟩
    obtain rfl := (fn0_function_l K hf).1.2 i b b' ib ib'
    exact inj.2 p q b ((Fr p b).mpr ⟨pP,pb⟩) qb'
  refine ⟨f,ff,?_⟩
  intro p pP
  obtain ⟨b,bB,pb⟩ := Ff.2.2 p pP
  obtain ⟨i,iw,ib⟩ := ho b bB
  exact ⟨i,iw,(fr i p).mpr ⟨iw,b,bB,ib,pb⟩⟩


include Z in
theorem ground_dense_enum (AC : W.Models ZFC) (e : FullMap W M)
    {w' R' : M.Domain} {P R : W.Domain}
    (real : Baire_d J w' R') (ad : AD_d J) (dc : Dc_d J w')
    (O : Cond_order_d W P R P)
    {f : M.Domain} (fn : M.IsSetFunctionFromTo J f w' (e.map P))
    (onto : M.IsSetSurjectiveOnto J f w' (e.map P)) :
    ∃ D g,(∀ E,W.mem E D ↔ Dense_set_d W P R P E) ∧
      M.IsSetFunctionFromTo J g w' (e.map D) ∧ M.IsSetSurjectiveOnto J g w' (e.map D) := by
  let T := ZFC.models_zf_l AC
  let L := kp_pair_l (ZF.modelsKP T)
  obtain ⟨D,family⟩ := dense_family_l T P R P
  have nonempty : W.mem P D := (family P).mpr
    ⟨fun q hq=>⟨hq,fun eq=>KP.mem_irrefl_d (ZF.modelsKP T) P (eq ▸ hq)⟩,
      fun q hq ne=>⟨q,below_refl_l O hq ne,hq⟩⟩
  obtain ⟨κ,card,f₀,bij⟩ := ZFC.cardinal_rep_l L AC D
  have of' := image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP T) K |>.mp card.1
  have fn' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full bij.1.1
  have onto' : M.IsSetSurjectiveOnto J (e.map f₀) (e.map κ) (e.map D) := by
    intro y yd
    obtain ⟨x,xd,rfl⟩ := (e.full D y).mp yd
    obtain ⟨a,ak,ax⟩ := bij.2 x xd
    exact ⟨e.map a,e.mem.mpr ak,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP T)) Z.1 ..).mp ax⟩
  have sub A (aD : M.mem A (e.map D)) : M.MemberSubset A (e.map P) := by
    obtain ⟨X,xd,rfl⟩ := (e.full D A).mp aD
    exact (image_subset_iff_l e.map e.inj e.full).mpr (fun q qx=>(((family X).mp xd).1 q qx).1)
  obtain ⟨g,gf,go⟩ := ordinal_enumerated_subsets_countable Z real ad dc fn onto of' fn' onto' sub
    ⟨e.map P,e.mem.mpr nonempty⟩
  exact ⟨D,g,family,fn0_function_l K gf,go⟩

include Z in
theorem mathias_branch_for_code (AC : W.Models ZFC) (e : FullMap W M)
    {w X U : W.Domain} {w' R' A b one : M.Domain}
    (hw : W.IsOmega w) (real : Baire_d J w' R') (ad : AD_d J) (dc : Dc_d J w')
    (ct : M.CardinalLessOrEqual J (e.map X) w')
    (ult : Maximal_d (ℳ:=W) X U)
    (split : ∀ V,W.mem V U → ∃ x y,W.mem x V ∧ W.mem y V ∧ M.mem (e.map x) A ∧ ¬ M.mem (e.map y) A) :
    ∃ F P R H h,Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) w X F ∧
      Cond_order_d W P R P ∧ (∀ p,W.mem p P ↔ MathiasCondition (ZFC.models_zf_l AC) w F X U p) ∧
      (∀ p q,Rd_entry_d p q R ↔ W.mem p P ∧ W.mem q P ∧ MathiasOrder p q) ∧
      M.MemberSubset H (e.map P) ∧ Generic_d W P R P (fun q=>M.mem (e.map q) H) ∧
      M.IsSetFunctionFromTo J h w' (e.map X) ∧ BitFit (M:=M) A b one h ∧
      ∀ p t C,KPair_d W p t C → MathiasTree (ZFC.models_zf_l AC) w F X U t C →
        (M.mem (e.map p) H ↔ TreeFits (M:=M) (e.map F) h (e.map t) (e.map C)) := by
  let T := ZFC.models_zf_l AC
  let L := kp_pair_l (ZF.modelsKP T)
  obtain ⟨F,space⟩ := ZF.fseq_space_exists_l L T hw X
  obtain ⟨P,R,O,pc,order⟩ := mathias_poset T (w:=w) (F:=F) (X:=X) (U:=U)
  obtain ⟨o,oe,ow⟩ := hw.1.1
  have of : W.mem o F := (space o).mpr ⟨o,ow,ds_empty_fun_l L oe⟩
  obtain ⟨C,tree⟩ := mathias_whole_tree T hw space ult of
  obtain ⟨p,pair⟩ := L.total o C
  have pP := (pc p).mpr ⟨o,C,pair,tree⟩
  have hw0 := image_omega_kp_l e.map e.inj e.full T K hw
  have ww := hw0.eq_l Z.1 real.1
  have fs := image_fseq_l T Z e.map e.inj e.full hw hw0 space
  have cf := ZF.countable_fseq_l J Z real.1 ct (ww ▸ fs)
  obtain ⟨κ,card,eP,bij⟩ := ZFC.cardinal_rep_l L AC P
  have of' := image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP T) K |>.mp card.1
  have fn' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full bij.1.1
  have onto' : M.IsSetSurjectiveOnto J (e.map eP) (e.map κ) (e.map P) := by
    intro y yd
    obtain ⟨x,xd,rfl⟩ := (e.full P y).mp yd
    obtain ⟨a,ak,ax⟩ := bij.2 x xd
    exact ⟨e.map a,e.mem.mpr ak,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP T)) Z.1 ..).mp ax⟩
  have shape q (qP : M.mem q (e.map P)) :
      ∃ t C,KPair_d M q t C ∧ M.mem t (e.map F) ∧ M.MemberSubset C (e.map F) := by
    obtain ⟨q0,qP0,rfl⟩ := (e.full P q).mp qP
    obtain ⟨t,C,pair,tree⟩ := (pc q0).mp qP0
    exact ⟨e.map t,e.map C,image_kpair_l e.map e.full pair,e.mem.mpr tree.1,
      (image_subset_iff_l e.map e.inj e.full).mpr (fun s sc=>(tree.2.2.1 s sc).1)⟩
  obtain ⟨f,ff,fo⟩ := pair_tree_family_countable Z real ad dc cf of' fn' onto'
    ⟨e.map p,e.mem.mpr pP⟩ shape
  obtain ⟨D,g,family,gf,go⟩ := ground_dense_enum Z AC e real ad dc O ff fo
  have fit : BitFit (M:=M) A b one (e.map o) := by
    rintro i x ⟨p,pp,po⟩
    obtain ⟨q,qo,_⟩ := (e.full o p).mp po
    exact (oe q qo).elim
  obtain ⟨H,sub,pH,gen,fit'⟩ := mathias_bit_generic Z T e hw real.1 dc space ult O pc order family gf go pair tree split fit
  obtain ⟨h,hf,hfit,read⟩ := mathias_generic_branch Z T e hw space ult pc order O sub gen fit'
  exact ⟨F,P,R,H,h,space,O,pc,order,sub,gen,ww ▸ hf,hfit,read⟩
#print axioms mathias_branch_for_code
#print axioms pair_tree_family_countable
end UltimateL.RouteCol
