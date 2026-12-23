import UltimateL_WoodinGHClopenLayerNames
import UltimateL_WoodinGHRealCollection
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
open Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z

/-- Redirect all values in the forbidden block to a single remaining
value. Every permitted value remains in the range of the new function. -/
theorem gh_surj_avoiding_block {R T S F e : M.Domain}
    (fn : M.IsSetFunctionFromTo J F R T) (onto : M.IsSetSurjectiveOnto J F R T)
    (et : M.mem e T) (es : ¬ M.mem e S) :
    ∃ G, M.IsSetFunctionFromTo J G R T ∧
      (∀ x y, Rd_entry_d x y G → ¬ M.mem y S) ∧
      (∀ y, M.mem y T → ¬ M.mem y S → ∃ x, M.mem x R ∧ Rd_entry_d x y G) := by
  obtainₛ (point) G,gf,read := ⟪x ∈ R ↦ y ∈ T |
    (y ∉ S ∧ rd_entry0_sat_l(x,y,F)) ∨ (GhEqual(y,e) ∧ ∃ z ∈ S, rd_entry0_sat_l(x,z,F))⟫ using J
  case value =>
    intro x xr
    obtain ⟨y,yt,xy⟩ := fn.2.2 x xr
    by_cases ys : M.mem y S
    · refine ⟨e,et,.inr ⟨rfl,y,ys,xy⟩,?_⟩
      rintro u (⟨us,xu⟩|⟨eu,_,_,_⟩)
      · exact (us ((fn.1.2 x y u xy xu) ▸ ys)).elim
      · exact eu.symm
    · refine ⟨y,yt,.inl ⟨ys,xy⟩,?_⟩
      rintro u (⟨_,xu⟩|⟨_,z,zs,xz⟩)
      · exact fn.1.2 x y u xy xu
      · exact (ys ((fn.1.2 x z y xz xy) ▸ zs)).elim
  refine ⟨G,gf,?_,?_⟩
  · intro x y xy
    rcases ((read x y).mp xy).2 with ⟨no,_⟩|⟨rfl,_,_,_⟩
    · exact no
    · exact es
  · intro y yt ys
    obtain ⟨x,xr,xy⟩ := onto y yt
    exact ⟨x,xr,(read x y).mpr ⟨xr,.inl ⟨ys,xy⟩⟩⟩

/-- Two tags and all their same-colour variants may be kept inside one
clopen block by using a reserved, third digit value for the upper tag. -/
theorem gh_index_third_digit {w f g : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d J w f g) :
    ∃ i d k h, M.mem i w ∧ M.mem h w ∧ Rd_entry_d i d f ∧ Rd_entry_d i k g ∧
      d ≠ k ∧ d ≠ h ∧ k ≠ h := by
  let K := ZF.modelsKP Z
  obtain ⟨i,d,k,iw,id',ik,ne⟩ := gh_index_separating_digit Z hw idx
  have dw := (idx.fst.bound_l id').2
  have kw := (idx.snd.bound_l ik).2
  have ord := hw.isOrdinal K
  rcases KP.ordinal_trichotomy_l K (ord.mem dw) (ord.mem kw) with eq|lt|gt
  · exact (ne eq).elim
  · obtain ⟨h,succ,hw'⟩ := hw.1.2 k kw
    have dh := (ord.mem hw').transitive k succ.predecessor_mem d lt
    exact ⟨i,d,k,h,iw,hw',id',ik,ne,fun eq => KP.mem_irrefl_d K h (eq ▸ dh),
      fun eq => KP.mem_irrefl_d K h (eq ▸ succ.predecessor_mem)⟩
  · obtain ⟨h,succ,hw'⟩ := hw.1.2 d dw
    have kh := (ord.mem hw').transitive d succ.predecessor_mem k gt
    exact ⟨i,d,k,h,iw,hw',id',ik,ne,fun eq => KP.mem_irrefl_d K h (eq ▸ succ.predecessor_mem),
      fun eq => KP.mem_irrefl_d K h (eq ▸ kh)⟩

set_predicate GhProtectedTagDispatch / ghProtectedTagDispatch_m (w R f g C L F B G c z) in M :=
  ⟪(c ∈ L ∧ rd_entry0_sat_l(c,z,F)) ∨
    (c ∉ L ∧ ∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,c) ∧
      ((c ∈ C ∧ rd_entry0_sat_l(a,z,B)) ∨ (c ∉ C ∧ rd_entry0_sat_l(a,z,G))))⟫

structure GhProtectedClopenLayerNames (w R f g T V H C L F U : M.Domain) : Prop where
  lower : GhClopenLayerNames Z w R f g T V H C
  retains : ∀ a x, Rd_entry_d a x F → Rd_entry_d a x H
  exclusive : ∀ a x, Rd_entry_d a x H → M.mem x U → M.mem a L

set_option maxHeartbeats 2100000 in
/-- Extend the designated protected real-name labelling unchanged.
No name outside L denotes an element of the protected carrier U.
Consequently the protected graph will have absolutely no new predecessors,
even though a separate clopen name block codes a larger low layer T. -/
theorem gh_construct_clopen_layer_names_with_base {w R f g T V F B L G U : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ut : M.MemberSubset U T) (tv : M.MemberSubset T V)
    (lowSpare : ∃ a, M.mem a T ∧ ¬ M.mem a U)
    (highSpare : ∃ e, M.mem e V ∧ ¬ M.mem e T)
    (lr : M.MemberSubset L R)
    (lab : ∀ c, M.mem c L → ∃ a, M.mem a R ∧
      (GhCodePair w f g a f c ∨ GhCodePair w f g a g c))
    (bf : Fn0_d L U G) (bo : M.IsSetSurjectiveOnto J G L U)
    (lit : GhLiteralAnchors (M := M) w R f g G)
    (vf : M.IsSetFunctionFromTo J F R V) (vo : M.IsSetSurjectiveOnto J F R V)
    (tf : M.IsSetFunctionFromTo J B R T) (to : M.IsSetSurjectiveOnto J B R T) :
    ∃ H C, GhProtectedClopenLayerNames Z w R f g T V H C L G U := by
  let K := ZF.modelsKP Z
  obtain ⟨a,at',au⟩ := lowSpare
  obtain ⟨e,ev,et⟩ := highSpare
  obtain ⟨B',bfn,brange,bonto⟩ := gh_surj_avoiding_block Z tf to at' au
  obtain ⟨F',ffn,frange,fronto⟩ := gh_surj_avoiding_block Z vf vo ev et
  obtain ⟨i,d,k,h,iw,hw,id',ik,dk,dn,kn⟩ := gh_index_third_digit Z real.1 idx
  obtain ⟨t,tf',it,tnf⟩ := gh_auxiliary_low_tag Z real.1 idx.fst iw id'
  obtain ⟨s,sf,sv⟩ := ZF.exists_constantFunction Z J (source := w) hw
  have ish := (sv i h).mpr ⟨iw,rfl⟩
  have tng : t ≠ g := fun eq => dk ((fn0_function_l K idx.snd).1.2 i d k (eq ▸ it) ik)
  have snf : s ≠ f := fun eq => dn ((fn0_function_l K idx.fst).1.2 i d h id' (eq ▸ ish))
  have sng : s ≠ g := fun eq => kn ((fn0_function_l K idx.snd).1.2 i k h ik (eq ▸ ish))
  have notF : ¬ Rd_entry_d i h f := fun ih => dn ((fn0_function_l K idx.fst).1.2 i d h id' ih)
  have notG : ¬ Rd_entry_d i h g := fun ih => kn ((fn0_function_l K idx.snd).1.2 i k h ik ih)
  have notT : ¬ Rd_entry_d i h t := fun ih => dn ((fn0_function_l K tf').1.2 i d h it ih)
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have fr a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  obtainₛ W,high := ⟪c ∈ R | GhLowTagColour(w,R,f,g,i,h,c)⟫
  obtainₛ C,colour := ⟪c ∈ R | c ∉ W⟫
  have code c a b (p : GhCodePair w f g a b c) (ar : M.mem a R) (br : M.mem b R) :
      M.mem c C ↔ ¬ Rd_entry_d i h b := by
    have cr := fr c p.1
    have highCode : M.mem c W ↔ Rd_entry_d i h b := by
      constructor
      · intro cw
        obtain ⟨_,a',ar',b',br',p',ib⟩ := (high c).mp cw
        exact (gh_codePair_inj Z idx (rf a' ar') (rf b' br') (rf a ar) (rf b br) p' p).2 ▸ ib
      · exact fun ib => (high c).mpr ⟨cr,a,ar,b,br,p,ib⟩
    exact (colour c).trans ((and_iff_right cr).trans (not_congr highCode))
  have included c (cl : M.mem c L) : M.mem c C := by
    obtain ⟨a,ar,p|p⟩ := lab c cl
    · exact (code c a f p ar (fr f idx.fst)).mpr notF
    · exact (code c a g p ar (fr g idx.snd)).mpr notG
  have disjoint a b c (ar : M.mem a R) (br : M.mem b R)
      (nf : b ≠ f) (ng : b ≠ g) (p : GhCodePair w f g a b c) : ¬ M.mem c L := by
    intro cl
    obtain ⟨a',ar',p'|p'⟩ := lab c cl
    · exact nf (gh_codePair_inj Z idx (rf a ar) (rf b br) (rf a' ar') idx.fst p p').2
    · exact ng (gh_codePair_inj Z idx (rf a ar) (rf b br) (rf a' ar') idx.snd p p').2
  have unique c y z (left : GhProtectedTagDispatch (M := M) w R f g C L G B' F' c y)
      (v : GhProtectedTagDispatch (M := M) w R f g C L G B' F' c z) : y = z := by
    rcases left with ⟨cl,cy⟩|⟨nl,a,ar,b,br,p,h⟩
    · rcases v with ⟨_,cz⟩|⟨nl,_⟩
      · exact (fn0_function_l K bf).1.2 c y z cy cz
      · exact (nl cl).elim
    · rcases v with ⟨cl,_⟩|⟨_,a',ar',b',br',p',j⟩
      · exact (nl cl).elim
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf a' ar') (rf b' br') p p'
      rcases h with ⟨lo,ay⟩|⟨hi,ay⟩
      · exact bfn.1.2 a y z ay (j.resolve_right (fun r => r.1 lo)).2
      · exact ffn.1.2 a y z ay (j.resolve_left (fun l => hi l.1)).2
  obtainₛ (via [unique]) H,hf,read := ⟪c ∈ R ↦ z ∈ V |
    GhProtectedTagDispatch(w,R,f,g,C,L,G,B',F',c,z)⟫ using J
  case total =>
    intro c cr
    by_cases cl : M.mem c L
    · obtain ⟨x,_,cx⟩ := bf.2.1 c cl
      exact ⟨x,.inl ⟨cl,cx⟩⟩
    obtain ⟨a,b,af,bf',p⟩ := gh_unpair_real Z idx (rf c cr)
    have ar := fr a af
    have br := fr b bf'
    by_cases lo : M.mem c C
    · obtain ⟨x,_,ax⟩ := bfn.2.2 a ar
      exact ⟨x,.inr ⟨cl,a,ar,b,br,p,.inl ⟨lo,ax⟩⟩⟩
    · obtain ⟨x,_,ax⟩ := ffn.2.2 a ar
      exact ⟨x,.inr ⟨cl,a,ar,b,br,p,.inr ⟨lo,ax⟩⟩⟩
  case bound =>
    rintro c z cr (⟨_,cz⟩|⟨_,_,_,_,_,_,⟨_,az⟩|⟨_,az⟩⟩)
    · exact tv z (ut z (bf.bound_l cz).2)
    · exact tv z (bfn.output_mem_of_pairMember az)
    · exact ffn.output_mem_of_pairMember az
  have hold c z (cz : Rd_entry_d c z G) :=
    (read c z).mpr ⟨lr c (bf.bound_l cz).1,.inl ⟨(bf.bound_l cz).1,cz⟩⟩
  refine ⟨H,C,⟨hf,?_,(fun x xc => ((colour x).mp xc).1),?_,?_,?_,
    (fun x c xr pair => hold c x (lit x c xr pair))⟩,hold,?_⟩
  · intro x xv
    by_cases xt : M.mem x T
    · by_cases xu : M.mem x U
      · obtain ⟨c,cl,cx⟩ := bo x xu
        exact ⟨c,lr c cl,hold c x cx⟩
      · obtain ⟨a,ar,ax⟩ := bonto x xt xu
        obtain ⟨c,p⟩ := gh_codePair_exists Z real.1 idx (rf a ar) tf'
        have cr := fr c p.1
        have lo := (code c a t p ar (fr t tf')).mpr notT
        exact ⟨c,cr,(read c x).mpr ⟨cr,.inr ⟨disjoint a t c ar (fr t tf') tnf tng p,
          a,ar,t,fr t tf',p,.inl ⟨lo,ax⟩⟩⟩⟩
    · obtain ⟨a,ar,ax⟩ := fronto x xv xt
      have sf' := fn0_of_function_l K sf
      obtain ⟨c,p⟩ := gh_codePair_exists Z real.1 idx (rf a ar) sf'
      have cr := fr c p.1
      have hi : ¬ M.mem c C := fun lo => ((code c a s p ar (fr s sf')).mp lo) ish
      exact ⟨c,cr,(read c x).mpr ⟨cr,.inr ⟨disjoint a s c ar (fr s sf') snf sng p,
        a,ar,s,fr s sf',p,.inr ⟨hi,ax⟩⟩⟩⟩
  · obtain ⟨c,p⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.fst
    exact ⟨c,(code c f f p (fr f idx.fst) (fr f idx.fst)).mpr notF⟩
  · intro x xr
    obtain ⟨n,nw,loc⟩ := gh_low_tag_colour_clopen Z real idx iw high x xr
    exact ⟨n,nw,fun y yr near =>
      ((colour x).trans (and_iff_right xr)).trans
        ((not_congr (loc y yr near)).trans ((colour y).trans (and_iff_right yr)).symm)⟩
  · intro c x cx
    rcases ((read c x).mp cx).2 with ⟨cl,bx⟩|⟨_,_,_,_,_,_,⟨lo,bx⟩|⟨hi,bx⟩⟩
    · exact iff_of_true (included c cl) (ut x (bf.bound_l bx).2)
    · exact iff_of_true lo (bfn.output_mem_of_pairMember bx)
    · exact iff_of_false hi (frange _ _ bx)
  · intro c x cx xu
    rcases ((read c x).mp cx).2 with ⟨cl,_⟩|⟨_,_,_,_,_,_,⟨_,bx⟩|⟨_,bx⟩⟩
    · exact cl
    · exact (brange _ _ bx xu).elim
    · exact (frange _ _ bx (ut x xu)).elim

#print axioms gh_construct_clopen_layer_names_with_base
end UltimateL.Intro.RankMarker
