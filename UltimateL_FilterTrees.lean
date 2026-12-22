import UltimateL_FilterSpace

/-!
# Encoding a residual filter by a pair of trees on an ordinal alphabet

Letters are pairs (j,h): j is a digit, h a condition code. At stage i
we require that some weaker condition reads j at i, the cone of h lies
in the ith dense open and on the specified side of the Baire certificate,
and all digits read above h are consistent. Extension of a word can
only add requirements. Every branch therefore generates a point.
-/
namespace UltimateL.Sealing.FMW
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro
universe u v
variable {M : Structure.{u}} {w R A H L N X τ f : M.Domain}


variable {B D Y F T : M.Domain}

set_predicate Above / above_m (H L N h i j) in M :=
  ⟪∃ a ∈ H, rd_entry0_sat_l(h,a,L) ∧ Digit(N,a,i,j)⟫

set_predicate Consistent / consistent_m (w H L N h) in M :=
  ⟪∀ i ∈ w, ∀ j ∈ w, ∀ k ∈ w, Above(H,L,N,h,i,j) → Above(H,L,N,h,i,k) → j = k⟫

set_predicate Mark / mark_m (w H L N X B D i y) in M :=
  ⟪∃ j ∈ w, ∃ h ∈ H, kpair0_sat_l(y,j,h) ∧ Above(H,L,N,h,i,j) ∧
    Consistent(w,H,L,N,h) ∧ Inside(X,h,D) ∧
    (∀ O, rd_entry0_sat_l(i,O,B) → Inside(X,h,O))⟫

set_predicate Track / track_m (L G s) in M :=
  ⟪(∀ i y, rd_entry0_sat_l(i,y,s) → rd_entry0_sat_l(i,y,G)) ∧
    ∀ i k y z j h b a, i ∈ k → rd_entry0_sat_l(i,y,s) → rd_entry0_sat_l(k,z,s) →
      kpair0_sat_l(y,j,h) → kpair0_sat_l(z,b,a) → rd_entry0_sat_l(a,h,L)⟫

structure Marked (w H L N X B D Y G : M.Domain) : Prop where
  read : ∀ i y, Rd_entry_d (M := M) i y G ↔ M.mem i w ∧ M.mem y Y ∧ Mark (M := M) w H L N X B D i y

structure WordTree (L G F T : M.Domain) : Prop where
  read : ∀ s, M.mem s T ↔ M.mem s F ∧ Track (M := M) L G s

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem marked_exists (w H L N X B D Y : M.Domain) :
    ∃ G, Marked (M := M) w H L N X B D Y G := by
  obtain ⟨K,hK⟩ := ZF.exists_cartesianProduct Z I w Y
  obtainₛ G,hG := ⟪a ∈ K | ∃ i y, kpair0_sat_l(a,i,y) ∧ Mark(w,H,L,N,X,B,D,i,y)⟫
  refine ⟨G,⟨fun i y => ⟨?_,?_⟩⟩⟩
  · rintro ⟨a,pair,ha⟩
    obtain ⟨ak,j,z,hj,m⟩ := (hG a).mp ha
    obtain ⟨i',hi,y',hy,pair'⟩ := (hK a).mp ak
    obtain ⟨rfl,rfl⟩ := I.injective pair hj
    obtain ⟨rfl,rfl⟩ := I.injective pair pair'
    exact ⟨hi,hy,m⟩
  · rintro ⟨hi,hy,mark⟩
    obtain ⟨a,pair⟩ := I.total i y
    exact ⟨a,pair,(hG a).mpr ⟨(hK a).mpr ⟨i,hi,y,hy,pair⟩,i,y,pair,mark⟩⟩

include Z in
theorem word_tree (L G F : M.Domain) :
    ∃ T, WordTree (M := M) L G F T := by
  obtainₛ T,hT := ⟪s ∈ F | Track(L,G,s)⟫
  exact ⟨T,⟨hT⟩⟩

variable {G t q : M.Domain}

theorem track_restrict (path : Track (M := M) L G q) (sub : M.MemberSubset t q) :
    Track (M := M) L G t := by
  have up {i y} : Rd_entry_d (M := M) i y t → Rd_entry_d (M := M) i y q :=
    fun ⟨p,code,ht⟩ => ⟨p,code,sub p ht⟩
  exact ⟨fun i y e => path.1 i y (up e),
    fun i k y z j h b a lt e d => path.2 i k y z j h b a lt (up e) (up d)⟩

theorem WordTree.tree (tree : WordTree (M := M) L G F T) :
    Tree_d (M := M) F T :=
  ⟨fun s hs => ((tree.read s).mp hs).1,
   fun s hs t ht sub => (tree.read t).mpr ⟨ht,track_restrict ((tree.read s).mp hs).2 sub⟩⟩

theorem WordTree.branch (tree : WordTree (M := M) L G F T) (track : Track (M := M) L G q) :
    Branch_d (M := M) F T q :=
  fun s hs sub => (tree.read s).mpr ⟨hs,track_restrict track sub⟩

theorem WordTree.track (tree : WordTree (M := M) L G F T) (hw : M.IsOmega w)
    (space : Fseq_space_d I w Y F) (fq : M.IsSetFunctionFromTo I q w Y)
    (br : Branch_d (M := M) F T q) : Track (M := M) L G q := by
  have part {k z} (kz : M.PairMember I k z q) : ∃ u,
      Track (M := M) L G u ∧ M.PairMember I k z u ∧
      ∀ i y, M.mem i k → M.PairMember I i y q → M.PairMember I i y u := by
    have hk := fq.input_mem_of_pairMember kz
    obtain ⟨n,succ,hn⟩ := hw.1.2 k hk
    obtain ⟨u,fu,r,_⟩ := ds_prefix_l I Z hw fq hn
    have member := br u ((space u).mpr ⟨n,hn,fu⟩) ((ds_restrict_iff_l I fu fq.1).mp r)
    exact ⟨u,((tree.read u).mp member).2,(r.2 _ _).mpr ⟨succ.predecessor_mem,kz⟩,
      fun i y hi e => (r.2 i y).mpr ⟨(succ i).mpr (.inl hi),e⟩⟩
  constructor
  · intro i y e
    obtain ⟨_,path,d,_⟩ := part e
    exact path.1 i y d
  · intro i k y z j h b a lt e d
    obtain ⟨_,path,kz,prev⟩ := part d
    exact path.2 i k y z j h b a lt (prev i y lt e) kz

/-- The local conditions extracted from a branch. For a generic lift J
the same interface applies even if J is not a set in the ground model. -/
structure ReadingFilter (w H L N : M.Domain) (J : M.Domain → Prop) : Prop where
  mem : ∀ h, J h → M.mem h H
  ne : ∃ h, J h
  up : ∀ h, J h → ∀ k, M.mem k H → Rd_entry_d (M := M) h k L → J k
  meet : ∀ h, J h → ∀ k, J k → ∃ a, J a ∧ Rd_entry_d (M := M) a h L ∧ Rd_entry_d (M := M) a k L
  ok : ∀ h, J h → Consistent (M := M) w H L N h

include Z in
theorem ReadingFilter.single {J} (d : ReadingFilter (M := M) w H L N J)
    {h a i j k} (hi : M.mem i w) (hj : M.mem j w) (hk : M.mem k w)
    (hh : J h) (ha : J a) (e : Digit (M := M) N h i j) (e' : Digit (M := M) N a i k) : j = k := by
  obtain ⟨b,hb,bh,ba⟩ := d.meet h hh a ha
  exact Z.1.eq_of_same_members _ _ (d.ok b hb i hi j hj k hk
    ⟨h,d.mem h hh,bh,e⟩ ⟨a,d.mem a ha,ba,e'⟩)

section Generated
variable (l : Refines (M := M) H L)
    (m : Marked (M := M) w H L N X B D Y G)
    (path : Track (M := M) L G q)
    (real : Baire_d I w R)
    (fq : M.IsSetFunctionFromTo I q w Y)
    {x r : M.Domain}
    (gen : ∀ a, M.mem a x ↔ M.mem a H ∧ ∃ i y j h, Rd_entry_d (M := M) i y q ∧
      KPair_d M y j h ∧ Rd_entry_d (M := M) h a L)

include Z path m in
theorem read_mark {i y j h} (e : Rd_entry_d (M := M) i y q) (k : KPair_d M y j h) :
    M.mem h H ∧ Above (M := M) H L N h i j ∧ Consistent (M := M) w H L N h ∧
    Inside (M := M) X h D ∧ ∀ O, Rd_entry_d (M := M) i O B → Inside (M := M) X h O := by
  obtain ⟨_,_,j',_,a,ha,code,ok⟩ := (m.read i y).mp (path.1 i y e)
  obtain ⟨rfl,rfl⟩ := I.injective code k
  exact ⟨ha,ok⟩

include l path m fq real gen in
theorem generated_filter :
    ReadingFilter (M := M) w H L N (fun a => M.mem a x) := by
  have letter {i y j h} (e : Rd_entry_d (M := M) i y q) (k : KPair_d M y j h) : M.mem h x := by
    have hh := (read_mark Z m path e k).1
    exact (gen h).mpr ⟨hh,i,y,j,h,e,k,l.refl h hh⟩
  refine ⟨fun h hh => ((gen h).mp hh).1,?_,?_,?_,?_⟩
  · obtain ⟨i,_,hi⟩ := real.1.1.1
    obtain ⟨y,_,e⟩ := fq.2.2 i hi
    obtain ⟨_,_,_,_,h,_,k,_⟩ := (m.read i y).mp (path.1 i y e)
    exact ⟨h,letter e k⟩
  · intro a ha b hb ab
    obtain ⟨_,i,y,j,h,e,k,ha'⟩ := (gen a).mp ha
    exact (gen b).mpr ⟨hb,i,y,j,h,e,k,l.trans ha' ab⟩
  · intro a ha b hb
    obtain ⟨_,i,y,j,h,e,k,ha'⟩ := (gen a).mp ha
    obtain ⟨_,u,z,v,g,e',k',gb⟩ := (gen b).mp hb
    rcases (real.1.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare i
      (fq.input_mem_of_pairMember e) u (fq.input_mem_of_pairMember e') with eq | lt | gt
    · have : i = u := Z.1.eq_of_same_members _ _ eq
      subst u
      have : y = z := fq.1.2 _ _ _ e e'
      subst z
      have : h = g := (I.injective k k').2
      subst g
      exact ⟨h,letter e k,ha',gb⟩
    · exact ⟨g,letter e' k',l.trans (path.2 _ _ _ _ _ _ _ _ lt e e' k k') ha',gb⟩
    · exact ⟨h,letter e k,ha',l.trans (path.2 _ _ _ _ _ _ _ _ gt e' e k' k) gb⟩
  · intro a ha
    obtain ⟨_,i,y,j,h,e,k,ha'⟩ := (gen a).mp ha
    have ok := (read_mark Z m path e k).2.2.1
    have up {u v} (av : Above (M := M) H L N a u v) : Above (M := M) H L N h u v := by
      obtain ⟨b,hb,ab,val⟩ := av
      exact ⟨b,hb,l.trans ha' ab,val⟩
    exact fun u hu v hv z hz av az => ok u hu v hv z hz (up av) (up az)

include l path m fq real gen in
theorem generated_reads (pr : M.IsLeftFunctionProjection I r q w w) :
    Reads (M := M) w N x r := by
  have d := generated_filter Z l m path real fq gen
  have reads {i j} (ij : M.PairMember I i j r) : ∃ b, M.mem b x ∧ Digit (M := M) N b i j := by
    obtain ⟨y,h,e,k⟩ := (pr.2 i j).mp ij
    obtain ⟨b,hb,hb',digit⟩ := (read_mark Z m path e k).2.1
    exact ⟨b,(gen b).mpr ⟨hb,i,y,j,h,e,k,hb'⟩,digit⟩
  intro i hi j hj
  refine ⟨reads,?_⟩
  rintro ⟨a,ha,ad⟩
  obtain ⟨k,hk,ik⟩ := pr.1.2.2 i hi
  obtain ⟨b,hb,bd⟩ := reads ik
  have : k = j := d.single Z hi hk hj hb ha bd ad
  exact this ▸ ik

include l path m real fq in
theorem branch_point (s : Space (M := M) w R H L N X τ f)
    (pr : M.IsLeftFunctionProjection I r q w w) :
    ∃ x, M.mem x X ∧ M.mem x D ∧ ResidualPoint (M := M) w τ B x ∧ Rd_entry_d (M := M) x r f := by
  obtainₛ x,hx := ⟪a ∈ H | ∃ i y j h, rd_entry0_sat_l(i,y,q) ∧
    kpair0_sat_l(y,j,h) ∧ rd_entry0_sat_l(h,a,L)⟫
  have d := generated_filter Z l m path real fq hx
  have read := generated_reads Z l m path real fq hx pr
  have hr := (real.2 r).mpr pr.1
  have xX := (s.points x).mpr ⟨d.mem,d.ne,d.up,d.meet,r,hr,read⟩
  have hits i (hi : M.mem i w) : M.mem x D ∧ ∀ O, Rd_entry_d (M := M) i O B → M.mem x O := by
    obtain ⟨y,_,iy⟩ := fq.2.2 i hi
    obtain ⟨_,_,j,_,h,hh,k,_,_,hD,all⟩ := (m.read i y).mp (path.1 _ _ iy)
    have hxin := (hx h).mpr ⟨hh,i,y,j,h,iy,k,l.refl h hh⟩
    exact ⟨hD x xX hxin,fun O edge => all O edge x xX hxin⟩
  obtain ⟨z,_,hz⟩ := real.1.1.1
  exact ⟨x,xX,(hits z hz).1,fun i hi O _ edge => (hits i hi).2 O edge,
    (s.read x r).mpr ⟨xX,hr,read⟩⟩

end Generated

/-- An arbitrary ground branch lies over f(x) for an actual residual x.
In particular one may apply the original, ground-model Baire certificate. -/
theorem ground_projection (real : Baire_d I w R) (l : Refines (M := M) H L)
    (s : Space (M := M) w R H L N X τ f)
    (words : Fseq_space_d I w Y F) (m : Marked (M := M) w H L N X B D Y G)
    (tree : WordTree (M := M) L G F T) {r}
    (proj : Tp_projection_d I w w Y F T r) :
    ∃ x, M.mem x X ∧ M.mem x D ∧ ResidualPoint (M := M) w τ B x ∧ Rd_entry_d (M := M) x r f := by
  obtain ⟨q,fq,br,pr⟩ := proj
  exact branch_point Z l m (tree.track Z real.1 words fq br) real fq s pr

end UltimateL.Sealing.FMW
