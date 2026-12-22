import UltimateL_SteelSupportTransport
import UltimateL_SteelInternalOrbit

/-! Coding an arbitrary predecessor by truncation on the ground model's
tagged finite sequences. The orbit for a string of length k has length
k+1, so even the root retains its final coordinate. -/

namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {w X Y q : M.Domain}

/-- Only the inclusion of all tagged words and the action on nonempty
words are needed for the orbit embedding. -/
def TaggedPrefix (w X Y q : M.Domain) : Prop :=
  (∀ k s z, M.mem k w → Fn0_d (M := M) k X s → KPair_d M z k s → M.mem z Y) ∧
  ∀ k s m t z z', M.mem k w → M.mem m w → M.SuccessorOf k m →
    Fn0_d (M := M) k X s → Fn0_d (M := M) m X t →
    (∀ a, M.mem a m → ∀ y, Rd_entry_d (M := M) a y t ↔ Rd_entry_d (M := M) a y s) →
    KPair_d M z k s → KPair_d M z' m t → Rd_entry_d (M := M) z z' q

include Z in
theorem exists_tagged_prefix (hw : M.IsOmega w) (X : M.Domain) :
    ∃ Y q, Fn0_d (M := M) Y Y q ∧ TaggedPrefix (M := M) w X Y q := by
  obtain ⟨_,Y,q,_,mem,fn,step⟩ := tagged_layer_support_exists Z (Z₀ := X) hw
  refine ⟨Y,q,fn,fun k s z hk fs hs => (mem z).mpr ⟨k,s,hk,fs,hs⟩,?_⟩
  intro k s m t z z' hk hm succ
  exact step k s m t z z' hk hm (fun a => (succ a).trans
    (or_congr_right ⟨Z.1.eq_of_same_members _ _,fun h => h ▸ fun _ => Iff.rfl⟩))

include Z in
theorem TaggedPrefix.image {N : Structure.{u}} (ZN : N.Models ZF) (e : FullMap M N)
    (hw : M.IsOmega w) (tag : TaggedPrefix (M := M) w X Y q) :
    TaggedPrefix (M := N) (e.map w) (e.map X) (e.map Y) (e.map q) := by
  let J := kp_pair_l (ZF.modelsKP ZN)
  have om := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZN) hw
  have pull {k s z} (hk : N.mem k (e.map w)) (fs : Fn0_d (M := N) k (e.map X) s)
      (pair : KPair_d N z k s) :
      ∃ a b c, M.mem a w ∧ Fn0_d (M := M) a X b ∧ KPair_d M c a b ∧
        e.map a = k ∧ e.map b = s ∧ e.map c = z := by
    obtain ⟨a,b,ha,fb,rfl,rfl⟩ := image_finite_function_pull_l Z ZN e.map e.inj e.full
      hw om hk (fn0_function_l (ZF.modelsKP ZN) fs)
    obtain ⟨c,hc⟩ := I.total a b
    exact ⟨a,b,c,ha,fn0_of_function_l (ZF.modelsKP Z) fb,hc,rfl,rfl,
      J.unique (image_kpair_l e.map e.full hc) pair⟩
  constructor
  · intro k s z hk fs pair
    obtain ⟨a,b,c,ha,fb,hc,rfl,rfl,rfl⟩ := pull hk fs pair
    exact e.mem.mpr (tag.1 a b c ha fb hc)
  · intro k s m t z z' hk hm succ fs ft pre h h'
    obtain ⟨a,b,c,ha,fb,hc,rfl,rfl,rfl⟩ := pull hk fs h
    obtain ⟨l,r,d,hl,fr,hd,rfl,rfl,rfl⟩ := pull hm ft h'
    apply mapped_edge e
    apply tag.2 a b l r c d ha hl _ fb fr _ hc hd
    · intro v
      constructor
      · intro hv
        rcases (succ _).mp (e.mem.mpr hv) with vl | eq
        · exact .inl (e.mem.mp vl)
        · have same : v = l := e.inj (ZN.1.eq_of_same_members _ _ eq)
          exact .inr (same ▸ fun _ => Iff.rfl)
      · rintro (vl | eq)
        · exact e.mem.mp ((succ _).mpr (.inl (e.mem.mpr vl)))
        · obtain rfl := Z.1.eq_of_same_members _ _ eq
          exact e.mem.mp ((succ _).mpr (.inr (fun _ => Iff.rfl)))
    · intro v hv y
      have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
      exact (edge v y r).trans ((pre _ (e.mem.mpr hv) (e.map y)).trans (edge v y b).symm)

#print axioms TaggedPrefix.image

include Z in
theorem Step.length_succ {Q x n m s t k l : M.Domain}
    (hw : M.IsOmega w) (labels : Labels (M := M) w Q)
    (step : Step (M := M) Q x n m)
    (ns : Rd_entry_d (M := M) n s Q) (mt : Rd_entry_d (M := M) m t Q)
    (hk : M.mem k w) (hl : M.mem l w)
    (fs : Fn0_d (M := M) k w s) (ft : Fn0_d (M := M) l w t) :
    M.SuccessorOf l k := by
  let K := ZF.modelsKP Z
  obtain ⟨_,fq⟩ := labels.1
  obtain ⟨s',t',ns',mt',sub,_,b,bt,bs,one⟩ := step
  obtain rfl := unique_edge fq ns' ns
  obtain rfl := unique_edge fq mt' mt
  obtain ⟨i,hi,y,_,pair⟩ := ft.1 b bt
  have ne : ¬ M.mem i k := by
    intro ik
    obtain ⟨v,_,p,hp,ps⟩ := fs.2.1 i ik
    obtain rfl := unique_edge ft ⟨p,hp,sub p ps⟩ ⟨b,pair,bt⟩
    exact bs (I.unique hp pair ▸ ps)
  have ol := (hw.isOrdinal K).mem hl
  have kl : M.mem k l := by
    rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem hk) (ol.mem hi) with eq | lt | gt
    · exact eq.symm ▸ hi
    · exact ol.transitive.memberSubset hi k lt
    · exact (ne gt).elim
  have missing (j : M.Domain) (hj : M.mem j l) (nj : ¬ M.mem j k) : j = i := by
    obtain ⟨v,_,p,hp,pt⟩ := ft.2.1 j hj
    have pb := one p pt (fun ps => nj (fs.bound_l ⟨p,hp,ps⟩).1)
    exact (I.injective (pb ▸ hp) pair).1
  intro j
  constructor
  · intro hj
    by_cases jk : M.mem j k
    · exact .inl jk
    · have eq := (missing j hj jk).trans (missing k kl (KP.mem_irrefl_d K k)).symm
      exact .inr (eq ▸ fun _ => Iff.rfl)
  · rintro (jk | eq)
    · exact ol.transitive.memberSubset kl j jk
    · exact (Z.1.eq_of_same_members j k eq).symm ▸ kl

#print axioms Step.length_succ

set_predicate OrbitEmbedding / orbitEmbedding_m (w X Y Q W n i) in M
    using (ZF.modelsKP Z).1, (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ s k l g, rd_entry0_sat_l(n,s,Q) ∧ k ∈ w ∧ fn0_sat_l(k,w,s) ∧
    l ∈ w ∧ Formula.satisfies_isSuccessor_iff(l,k) ∧ rd_entry0_sat_l(l,g,W) ∧
    fn0_sat_l(X,Y,i) ∧ ∀ a z, rd_entry0_sat_l(a,z,i) ↔ a ∈ X ∧
      ∃ t, rd_entry0_sat_l(a,t,g) ∧ kpair0_sat_l(z,l,t)⟫

include Z in
theorem orbit_embedding_table {Q W : M.Domain}
    (hw : M.IsOmega w) (labels : Labels (M := M) w Q)
    (tag : TaggedPrefix (M := M) w X Y q)
    (seq : M.IsSequenceOfLength I W w)
    (slices : ∀ l, M.mem l w → ∃ g, IsOrbitSlice_d X W l g) :
    ∃ C H, Fn0_d (M := M) w C H ∧
      ∀ n i, Rd_entry_d (M := M) n i H → OrbitEmbedding (M := M) w X Y Q W n i := by
  let K := ZF.modelsKP Z
  obtain ⟨C,pool⟩ := ZF.exists_functionSpace Z I X Y
  obtain ⟨_,fq⟩ := labels.1
  obtainₛ (point) H,fn,law := ⟪n ∈ w ↦ i ∈ C | OrbitEmbedding(w,X,Y,Q,W,n,i)⟫ using I
  case value =>
    intro n hn
    obtain ⟨s,_,ns⟩ := fq.2.1 n hn
    obtain ⟨k,hk,fs⟩ := (labels.2.1 s).mpr ⟨n,hn,ns⟩
    obtain ⟨l,succ,hl⟩ := hw.1.2 k hk
    obtain ⟨g,lg,U,words,fg⟩ := slices l hl
    obtainₛ (point) i,fi,read := ⟪a ∈ X ↦ z ∈ Y |
      ∃ t, rd_entry0_sat_l(a,t,g) ∧ kpair0_sat_l(z,l,t)⟫ using I
    case value =>
      intro a ha
      obtain ⟨t,ht,at'⟩ := fg.2.1 a ha
      obtain ⟨z,hz⟩ := I.total l t
      refine ⟨z,tag.1 l t z hl ((words t).mp ht) hz,⟨t,at',hz⟩,?_⟩
      rintro z' ⟨u,au,hz'⟩
      obtain rfl := unique_edge fg au at'
      exact I.unique hz hz'
    refine ⟨i,(pool i).mpr fi,⟨s,k,l,g,ns,hk,fs,hl,succ,lg,fn0_of_function_l K fi,read⟩,?_⟩
    rintro i' ⟨s',k',l',g',ns',_,fs',_,succ',lg',fi',read'⟩
    obtain rfl := unique_edge fq ns' ns
    obtain rfl := fs'.domain_eq_l Z.1 fs
    obtain rfl := succ'.eq Z.1 succ
    obtain rfl := seq.2.1.2 _ _ _ lg' lg
    exact fi.1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K fi').1.1
      (fun a z => (read a z).trans (read' a z).symm)
  exact ⟨C,H,fn0_of_function_l K fn,fun n i ni => ((law n i).mp ni).2⟩

#print axioms orbit_embedding_table

include Z in
/-- Replace any predecessor map by prefix truncation. Injectivity uses
the last entry of the successor-length orbit, also at length zero. -/
theorem RepresentsOn.tagged {Q R A T p : M.Domain}
    (rep : RepresentsOn (M := M) w R A T X p Q)
    (hw : M.IsOmega w) (labels : Labels (M := M) w Q)
    (fp : Fn0_d (M := M) X X p) (fq : Fn0_d (M := M) Y Y q)
    (tag : TaggedPrefix (M := M) w X Y q) :
    RepresentsOn (M := M) w R A T Y q Q := by
  obtain ⟨_,W,_,seq,slices,_,law⟩ := internal_orbit_family_exists Z hw fp
  obtain ⟨_,H,fn,rows⟩ := orbit_embedding_table Z hw labels tag seq slices
  have slice {l g} (hl : M.mem l w) (lg : Rd_entry_d (M := M) l g W) :
      ∃ U, (∀ t, M.mem t U ↔ Fn0_d (M := M) l X t) ∧ Fn0_d (M := M) X U g := by
    obtain ⟨g',lg',rest⟩ := slices l hl
    obtain rfl := seq.2.1.2 _ _ _ lg' lg
    exact rest
  apply rep.push Z hw fp fq fn
  · intro n i ni
    obtain ⟨_,k,l,g,_,hk,_,hl,succ,lg,fi,read⟩ := rows n i ni
    refine ⟨fn0_function_l (ZF.modelsKP Z) fi,?_⟩
    intro a b z az bz
    obtain ⟨_,t,at',zt⟩ := (read a z).mp az
    obtain ⟨_,u,bu,zu⟩ := (read b z).mp bz
    have tu := (I.injective zu zt).2
    subst u
    obtain ⟨prev,kp,_⟩ := slices k hk
    obtain ⟨_,words,fg⟩ := slice hl lg
    have last c (ct : Rd_entry_d (M := M) c t g) : Rd_entry_d (M := M) k c t := by
      obtain ⟨_,_,_,_,_,snoc⟩ := (law k l prev g hk hl succ kp lg c t).mp ct
      exact (snoc.1 k c).mpr (.inr ⟨rfl,rfl⟩)
    exact unique_edge ((words t).mp (fg.bound_l at').2) (last a at') (last b bu)
  · intro x _ n m i j ni mj step
    obtain ⟨s,k,l,g,ns,hk,fs,hl,sk,lg,_,read⟩ := rows n i ni
    obtain ⟨t,l',r,h,mt,hl',ft,hr,sl,rh,_,read'⟩ := rows m j mj
    have eql := (step.length_succ Z hw labels ns mt hk hl' fs ft).eq Z.1 sk
    subst l'
    intro b a ba y z by' az
    obtain ⟨_,u,au,zu⟩ := (read a z).mp az
    obtain ⟨_,v,bv,yv⟩ := (read' b y).mp by'
    obtain ⟨_,words,fg⟩ := slice hl lg
    obtain ⟨_,long,fh⟩ := slice hr rh
    obtain ⟨_,a',u',ba',au',snoc⟩ := (law l r g h hl hr sl lg rh b v).mp bv
    have eqa := unique_edge fp ba' ba
    subst a'
    have equ := unique_edge fg au' au
    subst u'
    refine tag.2 r v l u y z hr hl sl ((long v).mp (fh.bound_l bv).2)
      ((words u).mp (fg.bound_l au).2) ?_ yv zu
    intro d hd e
    refine ⟨fun de => (snoc.1 d e).mpr (.inl de),fun de => ?_⟩
    exact ((snoc.1 d e).mp de).resolve_right
      (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) l (eq.1 ▸ hd))

#print axioms RepresentsOn.tagged

section Tower
variable (CM : M.Models ZFC)
local_alias "ZG" => ZFC.models_zf_l CM
variable {δ V P U R T : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (rank : V_d (pairs CM) δ V)
    (carrier : Ct_carrier_d (pairs CM) w V P)
    (a : CountablePresentation CM order g)
local_alias "D" => extension_l M ZG P U P J
local_alias "e" => a.e.map
local_alias "i" => a.i.map
local_alias "j" => a.j

include hw rank carrier in
/-- No support or label normalization hypothesis is needed. The extension
can start with an arbitrary representation at the checked bound. -/
theorem normalized_iff_represents {A : D.Domain} :
    Normalized CM order g a w R T A ↔
      Represents (M := D) (e w) (i (j R)) A (e T) := by
  let O := ct_order_l ZG carrier order
  let CD := preserves_zfc_l O CM g
  let ZD := ZFC.models_zf_l CD
  let ID := kp_pair_l (ZF.modelsKP ZD)
  have om := image_omega_kp_l e a.e.inj a.e.full ZG (ZF.modelsKP ZD) hw
  have lift := fe_fn_image_l ZG.1 ZD.1 e a.e.inj a.e.full
  rw [normalized_iff_old_support CM order g hw rank carrier a]
  constructor
  · rintro ⟨Y,q,Q,fq,labels,S,G,rest⟩
    exact ⟨e Y,Q,e q,S,G,labels,(lift _ _ _).mp fq,rest⟩
  · rintro ⟨B,Q,p,S,G,labels,fp,rest⟩
    have rep : RepresentsOn (M := D) (e w) (i (j R)) A (e T) B p Q := ⟨S,G,rest⟩
    obtain ⟨β,card,eq⟩ := ZFC.cardinal_rep_l ID CD B
    obtain ⟨α,_,rfl⟩ := every_ordinal_old ZG O g a.e a.ground card.1
    obtain ⟨b,bij⟩ := eq.symm ZD ID
    obtain ⟨p',fp',old⟩ := rep.conjugate ZD om fp bij
    obtain ⟨Y,q,fq,tag⟩ := exists_tagged_prefix ZG hw α
    exact ⟨Y,q,Q,fq,labels,old.tagged ZD om labels fp' ((lift _ _ _).mp fq)
      (tag.image ZG ZD a.e hw)⟩

end Tower

#print axioms normalized_iff_represents
end UltimateL.Sealing.Measure
