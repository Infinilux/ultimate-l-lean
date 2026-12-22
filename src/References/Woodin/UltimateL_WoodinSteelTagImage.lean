import UltimateL_WoodinSteelTagConstruction
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! # One actual tagged sum, including branches added by forcing

All parameters and every tag are formed in the same ground model.
The test universe may have new branches and new reals. Fullness is
only used to recover old finite words, entries, and member trees.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
section Image
variable {N : Structure.{v}} (ZN : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
variable (j : M.Domain → N.Domain) (ji : Function.Injective j)
  (jf : ∀ a x, N.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x)

include Z ZN ji jf

private theorem mark_image {T p : M.Domain} :
    Steel_mark_d T p ↔ Steel_mark_d (j T) (j p) := by
  constructor
  · intro mark e he
    obtain ⟨e',ep,rfl⟩ := (jf p e).mp he
    obtain ⟨i,l,a,b,w,il,al,tb⟩ := mark e' ep
    exact ⟨j i,j l,j a,j b,j w,image_kpair_l j jf il,image_kpair_l j jf al,image_kpair_l j jf tb⟩
  · intro mark e he
    obtain ⟨i,l,a,b,w,il,al,tb⟩ := mark (j e) ((jf p (j e)).mpr ⟨e,he,rfl⟩)
    obtain ⟨i',l',il',rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZN.1 j ji jf il
    obtain ⟨a',w',al',rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZN.1 j ji jf al
    obtain ⟨T',b',tb',eq,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZN.1 j ji jf tb
    exact ⟨i',l',a',b',w',il',al',ji eq ▸ tb'⟩

private theorem drop_image {Y X d : M.Domain} (drop : Tv_drop_d I Y X d) :
    Tv_drop_d J (j Y) (j X) (j d) := by
  have ent := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have lift p q (h : Tv_drop_value_d I p q) : Tv_drop_value_d J (j p) (j q) := by
    obtain ⟨a,b,c,v,av,bc,ac⟩ := h
    exact ⟨j a,j b,j c,j v,image_kpair_l j jf av,image_kpair_l j jf bc,image_kpair_l j jf ac⟩
  refine ⟨image_function_l j ji jf drop.1,fun p q => ⟨?_,?_⟩⟩
  · intro pq
    obtain ⟨p',q',pq',rfl,rfl⟩ := (image_entries_l j jf drop.1.1.1 p q).mp pq
    obtain ⟨hp,h⟩ := (drop.2 p' q').mp pq'
    exact ⟨(jf Y (j p')).mpr ⟨p',hp,rfl⟩,lift _ _ h⟩
  · rintro ⟨pY,h⟩
    obtain ⟨p',hp,rfl⟩ := (jf Y p).mp pY
    obtain ⟨q',_,pq'⟩ := drop.1.2.2 p' hp
    have eq := (lift _ _ ((drop.2 p' q').mp pq').2).unique_l J h
    exact eq ▸ (ent p' q' d).mp pq'

private theorem tagged_image {w Y X F d T S : M.Domain}
    (space : Fseq_space_d I w Y F) (fd : M.IsSetFunctionFromTo I d Y X)
    (tag : Steel_tagged_d Z d F T S) : Steel_tagged_d ZN (j d) (j F) (j T) (j S) := by
  intro p
  have mem {a b : M.Domain} := image_member_l j ji jf (a:=a) (b:=b)
  constructor
  · intro h
    obtain ⟨p',hp,rfl⟩ := (jf S p).mp h
    obtain ⟨pF,m,q,qT,rec⟩ := (tag p').mp hp
    obtain ⟨n,_,fp⟩ := (space p').mp pF
    exact ⟨mem.mpr pF,(mark_image Z ZN j ji jf).mp m,j q,mem.mpr qT,
      image_fseq_recode_l Z ZN j ji jf fd fp rec⟩
  · rintro ⟨pF,m,q,qT,rec⟩
    obtain ⟨p',hp,rfl⟩ := (jf F p).mp pF
    obtain ⟨q',hq,rfl⟩ := (jf T q).mp qT
    obtain ⟨n,_,fp⟩ := (space p').mp hp
    obtain ⟨v,_,pv⟩ := ZF.fseq_compose_l I Z fd fp
    have eq := (image_fseq_recode_l Z ZN j ji jf fd fp pv).unique_l J ZN.1 rec
    exact mem.mpr ((tag p').mpr ⟨hp,(mark_image Z ZN j ji jf).mpr m,q',hq,ji eq ▸ pv⟩)
end Image

/-- A set-indexed family of arbitrary, initially *untagged* trees on
the same alphabet has a literal union-of-projections tree. This
continues to be the union of precisely their projections in every
full checked extension preserving ω. -/
theorem steel_sum_from_old_family {w A Γ X G old : M.Domain}
    (hw : M.IsOmega w) (letters : M.IsCartesianProduct I X A Γ)
    (small : Fseq_space_d I w X G) (trees : ∀ T, M.mem T old → Tree_d G T) :
    ∃ P Y F U : M.Domain, M.IsCartesianProduct I P old Γ ∧
      M.IsCartesianProduct I Y A P ∧ Fseq_space_d I w Y F ∧ Tree_d F U ∧
      ∀ {N : Structure.{v}} (ZN : N.Models ZF) (j : M.Domain → N.Domain)
        (_ji : Function.Injective j) (_jf : ∀ a x, N.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x),
        N.IsOmega (j w) → ∀ x : N.Domain,
        Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (j w) (j A) (j Y) (j F) (j U) x ↔
          ∃ T, M.mem T old ∧ Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (j w) (j A) (j X) (j G) (j T) x := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I old Γ
  obtain ⟨Y,alphabet⟩ := ZF.exists_cartesianProduct Z I A P
  obtain ⟨F,big⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨d,drop⟩ := tv_drop_l I Z prod alphabet letters
  obtain ⟨family,read,tagged,ts⟩ := steel_tagged_family Z drop.1 big small trees
  obtain ⟨U,un,tu⟩ := tagged_tree_union_exists Z ts
  refine ⟨P,Y,F,U,prod,alphabet,big,tu,?_⟩
  intro N ZN j ji jf hwN x
  have im {a b : M.Domain} := image_member_l j ji jf (a:=a) (b:=b)
  have precise {T S} (t : M.mem T old) (st : Steel_tagged_d Z d F T S) :=
    steel_tagged_projection ZN hwN (im.mpr t) (image_product_l j ji jf prod)
      (image_product_l j ji jf alphabet) (image_product_l j ji jf letters)
      (image_fseq_l Z ZN j ji jf hw hwN big) (image_fseq_l Z ZN j ji jf hw hwN small)
      (drop_image Z ZN j ji jf drop) (tagged_image Z ZN j ji jf big drop.1 st) (x:=x)
  refine (tagged_union_image Z ZN j ji jf hw hwN big ts tagged un x).trans ⟨?_,?_⟩
  · rintro ⟨S,Sf,hits⟩
    obtain ⟨T,To,tag⟩ := (read S).mp Sf
    exact ⟨T,To,(precise To tag).mp hits⟩
  · rintro ⟨T,To,hits⟩
    obtain ⟨S,tag⟩ := steel_tagged_exists Z d F T
    exact ⟨S,(read S).mpr ⟨T,To,tag⟩,(precise To tag).mpr hits⟩

#print axioms steel_sum_from_old_family
end UltimateL.Intro.WeakCollapse
