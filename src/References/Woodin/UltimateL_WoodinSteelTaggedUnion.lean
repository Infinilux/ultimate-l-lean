import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeDisjoint
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! # The literal union of an internally collected tagged family of negative trees

The family is one set of the ground model: an externally indexed list
of separately obtained trees does not suffice. A nonempty node fixes
its tag, so even a new branch of the union must choose one old tree.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Distinct tagged summands may share the empty word, but cannot
share a word containing a position. No uniform choice of branches. -/
def SeparatedTreeTags (family : M.Domain) : Prop :=
  ∀ T, M.mem T family → ∀ S, M.mem S family → ∀ t, M.mem t T → M.mem t S →
    (∃ p, M.mem p t) → T = S

include Z in
/-- An actual internal union and its tree law. -/
theorem tagged_tree_union_exists {family F : M.Domain}
    (trees : ∀ T, M.mem T family → Tree_d F T) :
    ∃ U, (∀ t, M.mem t U ↔ ∃ S, M.mem S family ∧ M.mem t S) ∧ Tree_d F U := by
  obtainₛ U, un := ⟪⋃family⟫
  refine ⟨U,un,fun t ht => ?_,?_⟩
  · obtain ⟨S,hS,tS⟩ := (un t).mp ht
    exact (trees S hS).1 t tS
  · intro t ht q qF qt
    obtain ⟨S,hS,tS⟩ := (un t).mp ht
    exact (un q).mpr ⟨S,hS,(trees S hS).2 t tS q qF qt⟩

/-- Prefix comparability and the length-one node identify a single
summand for the whole branch, including nonstandard natural lengths. -/
theorem tagged_union_branch {w Y F family U q : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w Y F)
    (trees : ∀ T, M.mem T family → Tree_d F T) (tag : SeparatedTreeTags family)
    (un : ∀ t, M.mem t U ↔ ∃ S, M.mem S family ∧ M.mem t S)
    (fq : M.IsSetFunctionFromTo I q w Y) :
    Branch_d F U q ↔ ∃ S, M.mem S family ∧ Branch_d F S q := by
  constructor
  · intro b
    obtain ⟨z,_,zw⟩ := hw.1.1
    obtain ⟨one,onez,ow⟩ := hw.1.2 z zw
    obtain ⟨s,fs,rs,_⟩ := ds_prefix_l I Z hw fq ow
    have sq := (ds_restrict_iff_l I fs fq.1).mp rs
    have sf := (space s).mpr ⟨one,ow,fs⟩
    obtain ⟨v,_,p,_,ps⟩ := fs.2.2 z onez.predecessor_mem
    obtain ⟨T,Tf,sT⟩ := (un s).mp (b s sf sq)
    refine ⟨T,Tf,fun t tf tq => ?_⟩
    obtain ⟨n,nw,ft⟩ := (space t).mp tf
    rcases ds_prefix_compare_l I Z.1 (hw.isOrdinal (ZF.modelsKP Z)) ow nw fs ft fq.1 sq tq with st | ts
    · obtain ⟨S,Sf,tS⟩ := (un t).mp (b t tf tq)
      have sS := (trees S Sf).2 t tS s sf st
      have eq := tag S Sf T Tf s sS sT ⟨p,ps⟩
      exact eq ▸ tS
    · exact (trees T Tf).2 s sT t tf ts
  · rintro ⟨T,Tf,br⟩ t ht tq
    exact (un t).mpr ⟨T,Tf,br t ht tq⟩

theorem tagged_union_projection {w A Y F family U x : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w Y F)
    (trees : ∀ T, M.mem T family → Tree_d F T) (tag : SeparatedTreeTags family)
    (un : ∀ t, M.mem t U ↔ ∃ S, M.mem S family ∧ M.mem t S) :
    Tp_projection_d I w A Y F U x ↔ ∃ T, M.mem T family ∧ Tp_projection_d I w A Y F T x := by
  constructor
  · rintro ⟨q,fq,br,left⟩
    obtain ⟨T,Tf,bt⟩ := (tagged_union_branch Z hw space trees tag un fq).mp br
    exact ⟨T,Tf,q,fq,bt,left⟩
  · rintro ⟨T,Tf,q,fq,br,left⟩
    exact ⟨q,fq,(tagged_union_branch Z hw space trees tag un fq).mpr ⟨T,Tf,br⟩,left⟩

/-- Checked-image transfer of union, tree laws and tag separation
together, without assuming that branches of an extension are old. -/
theorem tagged_union_image {N : Structure.{v}} (ZN : N.Models ZF)
    (j : M.Domain → N.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, N.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x)
    {w A Y F family U : M.Domain} (hw : M.IsOmega w) (hw' : N.IsOmega (j w))
    (space : Fseq_space_d I w Y F) (trees : ∀ T, M.mem T family → Tree_d F T)
    (tags : SeparatedTreeTags family)
    (un : ∀ t, M.mem t U ↔ ∃ S, M.mem S family ∧ M.mem t S) (x : N.Domain) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (j w) (j A) (j Y) (j F) (j U) x ↔
      ∃ T, M.mem T family ∧
        Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (j w) (j A) (j Y) (j F) (j T) x := by
  have moved {a b : M.Domain} := image_member_l j ji jf (a:=a) (b:=b)
  have tu : ∀ t, N.mem t (j U) ↔ ∃ S, N.mem S (j family) ∧ N.mem t S := by
    intro t
    constructor
    · rintro h
      obtain ⟨s,su,rfl⟩ := (jf U t).mp h
      obtain ⟨S,Sf,ss⟩ := (un s).mp su
      exact ⟨j S,moved.mpr Sf,moved.mpr ss⟩
    · rintro ⟨S,Sf,tS⟩
      obtain ⟨S',Sf',rfl⟩ := (jf family S).mp Sf
      obtain ⟨t',ts',rfl⟩ := (jf S' t).mp tS
      exact moved.mpr ((un t').mpr ⟨S',Sf',ts'⟩)
  have tt : ∀ T, N.mem T (j family) → Tree_d (j F) T := by
    intro T ht
    obtain ⟨s,sf,rfl⟩ := (jf family T).mp ht
    exact image_tree_l j ji jf (trees s sf)
  have tg : SeparatedTreeTags (j family) := by
    rintro T Tf S Sf t tT tS ⟨p,pt⟩
    obtain ⟨T',hT,rfl⟩ := (jf family T).mp Tf
    obtain ⟨S',hS,rfl⟩ := (jf family S).mp Sf
    obtain ⟨t',ht,rfl⟩ := (jf T' t).mp tT
    obtain ⟨p',pp,_⟩ := (jf t' p).mp pt
    exact congrArg j (tags T' hT S' hS t' ht (moved.mp tS) ⟨p',pp⟩)
  have read := tagged_union_projection ZN hw' (image_fseq_l Z ZN j ji jf hw hw' space)
    tt tg tu (A:=j A) (x:=x)
  refine read.trans ⟨?_,?_⟩
  · rintro ⟨T,hT,p⟩
    obtain ⟨s,sf,rfl⟩ := (jf family T).mp hT
    exact ⟨s,sf,p⟩
  · rintro ⟨s,sf,p⟩
    exact ⟨j s,moved.mpr sf,p⟩


/-- One fixed negative tree for every checked extension covered by one
of the collected summands. The summand may depend on the probe; the
ground positive tree and the assembled negative tree do not. Absolute
disjointness for other, insufficiently large summands is proved by
the ground ordinal rank of the synchronized branch tree, not assumed
in the extension. This statement is about actual checked extensions. -/
theorem fixed_negative_of_collected_tags
    {w A Γ Λ Y X F K T family : M.Domain} (hw : M.IsOmega w) (dc : Dc_d I w)
    (prod : M.IsCartesianProduct I X A Γ) (negProd : M.IsCartesianProduct I Y A Λ)
    (space : Fseq_space_d I w X K) (negSpace : Fseq_space_d I w Y F)
    (pos : Tree_d K T) (trees : ∀ S, M.mem S family → Tree_d F S)
    (tags : SeparatedTreeTags family)
    (disjoint : ∀ S, M.mem S family → ∀ x, Tp_projection_d I w A X K T x →
      ¬ Tp_projection_d I w A Y F S x) :
    ∃ U : M.Domain, Tree_d F U ∧
      (∀ u, M.mem u U ↔ ∃ S, M.mem S family ∧ M.mem u S) ∧
      ∀ {N : Structure.{v}} (ZN : N.Models ZF) (j : M.Domain → N.Domain)
        (_ji : Function.Injective j) (_jf : ∀ a x, N.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x),
        N.IsOmega (j w) →
        let J := kp_pair_l (ZF.modelsKP ZN)
        (∃ S, M.mem S family ∧ ∀ x, N.IsSetFunctionFromTo J x (j w) (j A) →
          Tp_projection_d J (j w) (j A) (j X) (j K) (j T) x ∨
          Tp_projection_d J (j w) (j A) (j Y) (j F) (j S) x) →
        ∀ x, N.IsSetFunctionFromTo J x (j w) (j A) →
          (Tp_projection_d J (j w) (j A) (j Y) (j F) (j U) x ↔
           ¬ Tp_projection_d J (j w) (j A) (j X) (j K) (j T) x) := by
  obtain ⟨U,un,tree⟩ := tagged_tree_union_exists Z trees
  refine ⟨U,tree,un,?_⟩
  intro N ZN j ji jf hwN J covered x fx
  have hits := tagged_union_image Z ZN j ji jf hw hwN negSpace trees tags un x (A:=A)
  constructor
  · intro left right
    obtain ⟨S,Sf,sx⟩ := hits.mp left
    exact tp_disjoint_image_l Z ZN j ji jf hw hwN dc prod negProd space negSpace pos (trees S Sf)
      (disjoint S Sf) x right sx
  · intro notPos
    obtain ⟨S,Sf,cov⟩ := covered
    exact hits.mpr ⟨S,Sf,(cov x fx).resolve_left notPos⟩

#print axioms fixed_negative_of_collected_tags

#print axioms tagged_tree_union_exists
#print axioms tagged_union_projection
#print axioms tagged_union_image
end UltimateL.Intro.WeakCollapse
