import UltimateL_WoodinIssue30FactorLetters
/-!
# The internal coordinate map sends old words to their precise factor images

Its image of a tree is a subtree, not assumed equal to the factor tree.
The finite lengths and every one of their indices may be nonstandard.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric SmallStep
namespace TwinGround
variable {C} (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK

open Measure
local_alias "Iw" => kp_pair_l kW
local_alias "In" => kp_pair_l kN
local_alias "Ik" => kp_pair_l kK
local_alias "lo" => F.u.map
local_alias "hi" => (F.v.map ∘ F.j)
variable {A R B Y D T S : F.W.Domain}


variable (nw : F.W.IsOmega F.n)
  {e r : F.N.Domain}
  (coord : CoordInj zN (lo F.n) (lo B) (hi B) (lo Y) (hi Y) r e)
  (read : ∀ t, F.W.mem t Y → F.N.PairMember In (lo t) (hi t) e)

include nw coord read in
theorem word_recode {s n : F.W.Domain} (nw' : F.W.mem n F.n)
    (fn : F.W.IsSetFunctionFromTo Iw s n Y) :
    Fseq_recode_d In e (lo s) (hi s) := by
  have small := image_function_l (hEN:=zN.1) (hPN:=KP.exists_pair kN)
    F.u.map F.u.inj F.u.full fn
  have large := image_function_l (hEN:=zN.1) (hPN:=KP.exists_pair kN)
    F.v.map F.v.inj F.v.full ((image_function F.cw F.ck F.elem).mp fn)
  obtain ⟨q,g,graph⟩ := ZF.fseq_compose_l In zN coord.inj.1 small
  have lower := image_entry_iff_l F.u.map F.u.inj F.u.full (KP.exists_pair kW) zN.1
  have upper := image_entry_iff_l F.v.map F.v.inj F.v.full (KP.exists_pair kK) zN.1
  have id := issue30_common_naturals zW zK zN F.u F.v F.elem nw F.fn (fun i _ => F.graph i)
  rw [←id n nw'] at large
  have agree (a : F.W.Domain) (an : F.W.mem a n) :
      ∃ b, F.N.PairMember In (lo a) b q ∧ F.N.PairMember In (lo a) b (hi s) := by
    obtain ⟨b,by',ab⟩ := fn.2.2 a an
    have high := (upper _ _ _).mp ((issue30_elem_entry zW zK F.elem _ _ _).mp ab)
    rw [←id a ((nw.isOrdinal kW).transitive n nw' a an)] at high
    exact ⟨hi b,(graph.2 _ _).mpr ⟨lo b,(lower _ _ _).mp ab,read b by'⟩,high⟩
  have eq : q = hi s := by
    apply Structure.IsSetRelation.eq_of_pairMember_iff zN.1 g.1.1 large.1.1
    intro a b
    constructor
    · intro edge
      obtain ⟨u,un,rfl⟩ := (F.u.full n a).mp (g.input_mem_of_pairMember edge)
      obtain ⟨v,h,h'⟩ := agree u un
      exact g.1.2 _ _ _ h edge ▸ h'
    · intro edge
      obtain ⟨u,un,rfl⟩ := (F.u.full n a).mp (large.input_mem_of_pairMember edge)
      obtain ⟨v,h,h'⟩ := agree u un
      exact large.1.2 _ _ _ h' edge ▸ h
  exact eq ▸ graph

include nw in
theorem branch_to_factor
    (small : F.W.IsCartesianProduct Iw Y F.n B)
    (large : F.K.IsCartesianProduct Ik (F.j Y) (F.j F.n) (F.j B))
    (words : Fseq_space_d Iw F.n Y D) (highWords : Fseq_space_d Ik (F.j F.n) (F.j Y) (F.j D))
    (tree : Tree_d (M:=F.W) D T) {x : F.N.Domain}
    (branch : Tp_projection_d In (lo F.n) (lo F.n) (lo Y) (lo D) (lo T) x) :
    Tp_projection_d In (hi F.n) (hi F.n) (hi Y) (hi D) (hi T) x := by
  obtain ⟨ι,f,fj,letters⟩ := F.letter_injection nw small large
  have on := image_omega_kp_l F.u.map F.u.inj F.u.full zW kN nw
  have ok := issue30_elem_omega F.elem nw
  have on' := image_omega_kp_l F.v.map F.v.inj F.v.full zK kN ok
  have up := image_fseq_l zK zN F.v.map F.v.inj F.v.full ok on' highWords
  have eq : lo F.n = hi F.n := issue30_common_omega zW zK zN F.u F.v F.elem nw
  change Fseq_space_d In (hi F.n) (hi Y) (hi D) at up
  rw [←eq] at up ⊢
  obtain ⟨U,_,nodes,proj⟩ := recode_tree_of_inj zN on fj
    (image_fseq_l zW zN F.u.map F.u.inj F.u.full nw on words) up
    (image_tree_l F.u.map F.u.inj F.u.full tree)
  have sub : F.N.MemberSubset U (hi T) := by
    intro s hs
    obtain ⟨_,t,ht,recoded⟩ := (nodes s).mp hs
    obtain ⟨p,hp,rfl⟩ := (F.u.full T t).mp ht
    obtain ⟨n,hn,fn⟩ := (words p).mp (tree.1 p hp)
    have same := recoded.unique_l In zN.1 (F.word_recode nw fj letters hn fn)
    exact same.symm ▸ F.v.mem.mpr ((issue30_elem_mem F.elem p T).mp hp)
  obtain ⟨u,fn,path,left⟩ := (proj x).mpr branch
  exact ⟨u,fn,fun s hs h => sub s (path s hs h),left⟩

end TwinGround
#print axioms TwinGround.word_recode
#print axioms TwinGround.branch_to_factor
end UltimateL.Intro.WeakCollapse.Steel66
