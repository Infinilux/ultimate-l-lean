import UltimateL_WoodinSteelMixedNativeChecks
import UltimateL_CommonOuter

/-! The mixed tree is fixed on the first ambient model, and its node
interpretation on the same native quotient table remains exact after
another full inclusion. Only finite gate semantics are asserted here. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v z
variable {M : Structure.{u}} {N : Structure.{v}} {O : Structure.{z}}
variable (Z : M.Models ZF) (W : N.Models ZF) (H : O.Models ZF)
variable (e : FullMap M N) (g : FullMap N O)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include W H in
private theorem moved_ready {w P Q T s U₀ k t n U : M.Domain} {V idx i : N.Domain} :
    SteelMixedReady e.map w P Q T s U₀ k V idx t n U i ↔
      SteelMixedReady (fun a => g.map (e.map a)) w P Q T s U₀ k (g.map V) (g.map idx) t n U (g.map i) := by
  have edge := image_entry_iff_l g.map g.inj g.full (KP.exists_pair (ZF.modelsKP W)) H.1
  constructor
  · rintro ⟨ik,ti,l,lk,su,ft,fv,nu,ca⟩
    exact ⟨g.mem.mpr ik,(edge _ _ _).mp ti,l,lk,su,ft,
      (rq_fn_image_l W H g.map g.inj g.full _ _ _).mp fv,nu,ca⟩
  · rintro ⟨ik,ti,l,lk,su,ft,fv,nu,ca⟩
    exact ⟨g.mem.mp ik,(edge _ _ _).mpr ti,l,lk,su,ft,
      (rq_fn_image_l W H g.map g.inj g.full _ _ _).mpr fv,nu,ca⟩

include W H in
private theorem moved_checks {w P Q T s U₀ θ J₀ k : M.Domain} {V idx f : N.Domain} :
    SteelMixedChecks e.map w P Q T s U₀ θ J₀ k V idx f ↔
      SteelMixedChecks (fun a => g.map (e.map a)) w P Q T s U₀ θ J₀ k (g.map V) (g.map idx) (g.map f) := by
  have edge := image_entry_iff_l g.map g.inj g.full (KP.exists_pair (ZF.modelsKP W)) H.1
  constructor
  · intro h
    constructor
    · intro t n U i r a ia
      obtain ⟨i,_,rfl⟩ := (g.full (e.map k) i).mp r.1
      exact h.1 _ _ _ _ ((moved_ready W H e g).mpr r) _ ((edge _ _ _).mpr ia)
    · intro t t' n m U U' i j r r' su tt a b ia jb
      obtain ⟨i,_,rfl⟩ := (g.full (e.map k) i).mp r.1
      obtain ⟨j,_,rfl⟩ := (g.full (e.map k) j).mp r'.1
      exact h.2 _ _ _ _ _ _ _ _ ((moved_ready W H e g).mpr r) ((moved_ready W H e g).mpr r')
        su tt _ _ ((edge _ _ _).mpr ia) ((edge _ _ _).mpr jb)
  · intro h
    exact ⟨fun _ _ _ _ r a ia => h.1 _ _ _ _ ((moved_ready W H e g).mp r) _ ((edge _ _ _).mp ia),
      fun _ _ _ _ _ _ _ _ r r' su tt a b ia jb => h.2 _ _ _ _ _ _ _ _ ((moved_ready W H e g).mp r)
        ((moved_ready W H e g).mp r') su tt _ _ ((edge _ _ _).mp ia) ((edge _ _ _).mp jb)⟩

include Z W in
private theorem mixed_node {w P Q T U₀ θ C J₀ Λ : M.Domain} {V idx b : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ x, M.mem x P) (chart : Rq_pool_quotients_d Z w P θ U₀ C J₀)
    (sub : N.MemberSubset V (e.map U₀)) :
    Rq_complement_node_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map θ) (e.map J₀) (e.map Λ) b ↔
    ∃ k s f : M.Domain, M.mem k w ∧ Fn0_d k w s ∧ Fn0_d k Λ f ∧ Td_zip_d (e.map s) (e.map f) b ∧
      SteelMixedChecks e.map w P Q T s U₀ θ J₀ k V idx (e.map f) := by
  have wN := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  have fn {k A f : M.Domain} := rq_fn_image_l Z W e.map e.inj e.full k A f
  constructor
  · rintro ⟨k,kw,s,f,hx,hf,zip,h⟩
    obtain ⟨k,kw₀,rfl⟩ := (e.full w k).mp kw
    obtain ⟨l,s₀,_,s0,ek,rfl⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw wN
      (e.mem.mpr kw₀) (fn0_function_l (ZF.modelsKP W) hx)
    have eq := e.inj ek
    subst l
    obtain ⟨l,f₀,_,f0,ek,rfl⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw wN
      (e.mem.mpr kw₀) (fn0_function_l (ZF.modelsKP W) hf)
    have eq := e.inj ek
    subst l
    exact ⟨k,s₀,f₀,kw₀,fn0_of_function_l K s0,fn0_of_function_l K f0,zip,
      (steel_mixed_finite_checks Z W e.map e.inj e.full hw kw₀ inh chart sub
        (fun _ _ h => (hf.bound_l h).2)).mp h⟩
  · rintro ⟨k,s,f,kw,sf,ff,zip,ch⟩
    have hf := fn.mp ff
    exact ⟨e.map k,e.mem.mpr kw,e.map s,e.map f,fn.mp sf,hf,zip,
      (steel_mixed_finite_checks Z W e.map e.inj e.full hw kw inh chart sub
        (fun _ _ h => (hf.bound_l h).2)).mpr ch⟩

include Z W H in
theorem steel_mixed_node_after_full_copy {w P Q T U₀ θ C J₀ Λ : M.Domain} {V idx b : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ x, M.mem x P) (chart : Rq_pool_quotients_d Z w P θ U₀ C J₀)
    (sub : N.MemberSubset V (e.map U₀)) (rb : N.IsSetRelation J b) :
    Rq_complement_node_d (e.map w) (e.map P) (e.map Q) (e.map T) V idx (e.map θ) (e.map J₀) (e.map Λ) b ↔
    Rq_complement_node_d (g.map (e.map w)) (g.map (e.map P)) (g.map (e.map Q)) (g.map (e.map T))
      (g.map V) (g.map idx) (g.map (e.map θ)) (g.map (e.map J₀)) (g.map (e.map Λ)) (g.map b) := by
  have zip {k s f : M.Domain} (sf : Fn0_d k w s) (ff : Fn0_d k Λ f) :=
    rq_zip_image_l W H g.map g.inj g.full
      (fn0_function_l (ZF.modelsKP W) ((rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp sf)).1.1
      (fn0_function_l (ZF.modelsKP W) ((rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp ff)).1.1 rb
  have lifted := (image_subset_iff_l g.map g.inj g.full).mpr sub
  refine (mixed_node Z W e hw inh chart sub).trans (Iff.trans ?_ (mixed_node Z H (e.composed g) hw inh chart lifted).symm)
  constructor
  · rintro ⟨k,s,f,kw,sf,ff,zp,ch⟩
    exact ⟨k,s,f,kw,sf,ff,(zip sf ff).mp zp,(moved_checks W H e g).mp ch⟩
  · rintro ⟨k,s,f,kw,sf,ff,zp,ch⟩
    exact ⟨k,s,f,kw,sf,ff,(zip sf ff).mpr zp,(moved_checks W H e g).mpr ch⟩

include Z W in
/-- Build one actual tree before choosing the next outer universe.
Its checked copy in every outer ZF model recognizes exactly the
existence of a complete label assignment satisfying the same tests,
including on reals not in the first ambient universe. -/
theorem steel_mixed_tree_after_full_copy {w P Q T U₀ θ C J₀ Λ : M.Domain} {V idx Y F : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ x, M.mem x P) (chart : Rq_pool_quotients_d Z w P θ U₀ C J₀)
    (sub : N.MemberSubset V (e.map U₀))
    (product : N.IsCartesianProduct J Y (e.map w) (e.map Λ)) (words : Fseq_space_d J (e.map w) Y F) :
    ∃ S, Tree_d F S ∧
      ∀ {B : Structure.{z}} (L : B.Models ZF) (a : FullMap N B),
        let I := kp_pair_l (ZF.modelsKP L)
        ∀ x, Fn0_d (a.map (e.map w)) (a.map (e.map w)) x →
          (Tp_projection_d I (a.map (e.map w)) (a.map (e.map w)) (a.map Y) (a.map F) (a.map S) x ↔
          ∃ f, Fn0_d (a.map (e.map w)) (a.map (e.map Λ)) f ∧
            Rq_checks_d (a.map (e.map w)) (a.map (e.map P)) (a.map (e.map Q)) (a.map (e.map T))
              (a.map V) (a.map idx) (a.map (e.map θ)) (a.map (e.map J₀)) (a.map (e.map w)) x f) := by
  have wN := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  obtain ⟨S,tree,nodes,_⟩ := rq_complement_tree_l W (P:=e.map P) (Q:=e.map Q) (T:=e.map T)
    (U_t:=V) (e:=idx) (θ:=e.map θ) (J:=e.map J₀) wN product words
  refine ⟨S,tree,?_⟩
  intro B L a I
  have wB := image_omega_kp_l a.map a.inj a.full W (ZF.modelsKP L) wN
  have pb := image_product_l (hEN:=L.1) (hPN:=KP.exists_pair (ZF.modelsKP L)) a.map a.inj a.full product
  have wb := image_fseq_l W L a.map a.inj a.full wN wB words
  obtain ⟨R,_,nr,read⟩ := rq_complement_tree_l L (P:=a.map (e.map P)) (Q:=a.map (e.map Q)) (T:=a.map (e.map T))
    (U_t:=a.map V) (e:=a.map idx) (θ:=a.map (e.map θ)) (J:=a.map (e.map J₀)) wB pb wb
  have eq := L.1.eq_of_same_members (a.map S) R (fun b => by
    constructor
    · intro bs
      obtain ⟨c,cs,rfl⟩ := (a.full S b).mp bs
      obtain ⟨cf,node⟩ := (nodes c).mp cs
      obtain ⟨l,_,ft⟩ := (words c).mp cf
      exact (nr _).mpr ⟨a.mem.mpr cf,(steel_mixed_node_after_full_copy Z W L e a hw inh chart sub ft.1.1).mp node⟩
    · intro br
      obtain ⟨bf,node⟩ := (nr _).mp br
      obtain ⟨c,cf,rfl⟩ := (a.full F b).mp bf
      obtain ⟨l,_,ft⟩ := (words c).mp cf
      exact a.mem.mpr ((nodes c).mpr ⟨cf,(steel_mixed_node_after_full_copy Z W L e a hw inh chart sub ft.1.1).mpr node⟩))
  exact eq.symm ▸ read

#print axioms steel_mixed_node_after_full_copy
#print axioms steel_mixed_tree_after_full_copy
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
