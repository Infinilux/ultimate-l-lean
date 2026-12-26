import UltimateL_WoodinGHDiagonalLegality

/-! Actual finite diagonal maps, with challenge and deadline outputs.
The extended finite representative/address words are inputs. All claims
about the local map refer to the same coordinate and the same graph. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhSlicePair / ghSlicePair_m (m F A d x a) in M :=
  ⟪∃ i ∈ m, GhSliceCoordinate(F,d,i,x) ∧ rd_entry0_sat_l(i,a,A)⟫

set_predicate GhSliceAddressEq / ghSliceAddressEq_m (A i j) in M :=
  ⟪∃ a, rd_entry0_sat_l(i,a,A) ∧ rd_entry0_sat_l(j,a,A)⟫

set_predicate GhSliceValueEq / ghSliceValueEq_m (F d i j) in M :=
  ⟪∃ x, GhSliceCoordinate(F,d,i,x) ∧ GhSliceCoordinate(F,d,j,x)⟫

set_predicate GhSliceDomainAt / ghSliceDomainAt_m (V F d i) in M :=
  ⟪∃ P x, rd_entry0_sat_l(d,P,V) ∧ GhSliceCoordinate(F,d,i,x) ∧ x ∈ P⟫

include Z in
theorem gh_slice_coordinate_unique {m H D κ F d i x y : M.Domain}
    (ff : Fn0_d m H F) (ranks : ∀ f, M.mem f H → Fn0_d D κ f)
    (ix : GhSliceCoordinate (M:=M) F d i x) (iy : GhSliceCoordinate (M:=M) F d i y) : x = y := by
  obtain ⟨f,iff',dx⟩ := ix
  obtain ⟨g,ig,dy⟩ := iy
  have e := (fn0_function_l K ff).1.2 i f g iff' ig
  subst g
  exact (fn0_function_l K (ranks f (ff.bound_l iff').2)).1.2 d x y dx dy

include Z in
theorem gh_slice_graph_exists {m H D κ X F A d : M.Domain}
    (ff : Fn0_d m H F) (af : Fn0_d m X A) (ranks : ∀ f, M.mem f H → Fn0_d D κ f) :
    ∃ h, M.IsSetRelation J h ∧
      ∀ x a, Rd_entry_d x a h ↔ GhSlicePair (M:=M) m F A d x a := by
  obtainₛ V,un := ⟪κ ∪ X⟫
  obtainₛ T,tr,read := ⟪x,a ∈ V | GhSlicePair(m,F,A,d,x,a)⟫ using J
  refine ⟨T,tr.1,fun x a => (read x a).trans ⟨fun h => h.2.2,?_⟩⟩
  rintro ⟨i,im,⟨f,if',dx⟩,ia⟩
  exact ⟨(un x).mpr (.inl ((ranks f (ff.bound_l if').2).bound_l dx).2),
    (un a).mpr (.inr (af.bound_l ia).2),i,im,⟨f,if',dx⟩,ia⟩

include Z in
theorem gh_slice_address_eq_large {D U H κ m X F A q i j : M.Domain}
    (ff : Fn0_d m H F) (af : Fn0_d m X A)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f)
    (represent : ∀ k f a, Rd_entry_d k f F → Rd_entry_d k a A → Rd_entry_d f a q)
    (kernel : ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q → (a=b ↔ Rp_eq_d κ U f g))
    (im : M.mem i m) (jm : M.mem j m) :
    GhSliceAddressEq (M:=M) A i j ↔
      ∃ B, M.mem B U ∧ ∀ d, M.mem d B → GhSliceValueEq (M:=M) F d i j := by
  obtain ⟨f,fH,if'⟩ := ff.2.1 i im
  obtain ⟨g,_,jg⟩ := ff.2.1 j jm
  obtain ⟨a,_,ia⟩ := af.2.1 i im
  obtain ⟨b,_,jb⟩ := af.2.1 j jm
  have addr : GhSliceAddressEq (M:=M) A i j ↔ a=b := by
    constructor
    · rintro ⟨c,ic,jc⟩
      exact ((fn0_function_l K af).1.2 i a c ia ic).trans ((fn0_function_l K af).1.2 j c b jc jb)
    · intro e
      exact ⟨a,ia,e.symm ▸ jb⟩
  refine addr.trans ((kernel f g a b (represent i f a if' ia) (represent j g b jg jb)).trans ⟨?_,?_⟩)
  · rintro ⟨B,bu,eq⟩
    refine ⟨B,bu,fun d db => ?_⟩
    obtain ⟨x,_,dx,dy⟩ := eq d db
    exact ⟨x,⟨f,if',dx⟩,⟨g,jg,dy⟩⟩
  · rintro ⟨B,bu,eq⟩
    refine ⟨B,bu,fun d db => ?_⟩
    obtain ⟨x,⟨v,iv,dx⟩,⟨u,ju,dy⟩⟩ := eq d db
    have ef := (fn0_function_l K ff).1.2 i v f iv if'
    have eg := (fn0_function_l K ff).1.2 j u g ju jg
    have dxf : Rd_entry_d d x f := ef ▸ dx
    exact ⟨x,((ranks f fH).bound_l dxf).2,dxf,eg ▸ dy⟩

include Z in
theorem gh_slice_signed_eq_large {D U A F i j : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (equal : GhSliceAddressEq (M:=M) A i j ↔
      ∃ B, M.mem B U ∧ ∀ d, M.mem d B → GhSliceValueEq (M:=M) F d i j) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B →
      (GhSliceAddressEq (M:=M) A i j ↔ GhSliceValueEq (M:=M) F d i j) := by
  by_cases yes : GhSliceAddressEq (M:=M) A i j
  · obtain ⟨B,bu,ok⟩ := equal.mp yes
    exact ⟨B,bu,fun d db => ⟨fun _ => ok d db,fun _ => yes⟩⟩
  · obtainₛ P,pow := ⟪𝒫(D)⟫
    obtainₛ A',test := ⟪d ∈ D | GhSliceValueEq(F,d,i,j)⟫
    obtainₛ C,opp := ⟪d ∈ D | d ∉ A'⟫
    rcases FilterZF.maximal_decides_d K pow ultra
      (fun d dx => ((test d).mp dx).1) opp with yes'|cu
    · exact (yes (equal.mpr ⟨A',yes',fun d dd => ((test d).mp dd).2⟩)).elim
    · exact ⟨C,cu,fun d dc => ⟨fun h => (yes h).elim,fun h =>
        (((opp d).mp dc).2 ((test d).mpr ⟨((opp d).mp dc).1,h⟩)).elim⟩⟩

private set_predicate GhSliceEqualityTask / ghSliceEqualityTask_m (A F p d) in M :=
  ⟪∃ i j, kpair0_sat_l(p,i,j) ∧ (GhSliceAddressEq(A,i,j) ↔ GhSliceValueEq(F,d,i,j))⟫

include Z in
theorem gh_slice_finite_equality {w D U m A F : M.Domain}
    (hw : M.IsOmega w) (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (mw : M.mem m w)
    (equal : ∀ i, M.mem i m → ∀ j, M.mem j m → (GhSliceAddressEq (M:=M) A i j ↔
      ∃ B, M.mem B U ∧ ∀ d, M.mem d B → GhSliceValueEq (M:=M) F d i j)) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∀ i, M.mem i m → ∀ j, M.mem j m →
      (GhSliceAddressEq (M:=M) A i j ↔ GhSliceValueEq (M:=M) F d i j) := by
  let base := ultra.1.base_l
  obtainₛ P,pp := ⟪m × m⟫ using J
  have mf : Finite_d J w m := ⟨m,mw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩
  have pf := ZF.finite_product_l J Z hw mf mf pp
  obtainₛ V,un := ⟪P ∪ D⟫
  obtainₛ R,_rel,read := ⟪p,d ∈ V | GhSliceEqualityTask(A,F,p,d)⟫ using J
  have each p (ph : M.mem p P) : ∃ B, M.mem B U ∧ ∀ d, M.mem d B → Rd_entry_d p d R := by
    obtain ⟨i,im,j,jm,pr⟩ := (pp p).mp ph
    obtain ⟨B,bu,law⟩ := gh_slice_signed_eq_large Z ultra (equal i im j jm)
    exact ⟨B,bu,fun d db => (read p d).mpr ⟨(un p).mpr (.inl ph),
      (un d).mpr (.inr (base.bounds B bu d db)),i,j,pr,law d db⟩⟩
  obtain ⟨B,bu,meet⟩ := gh_diagonal_finite_relation_meet Z hw base pf each
  refine ⟨B,bu,fun d db i im j jm => ?_⟩
  obtain ⟨p,pr⟩ := J.total i j
  obtain ⟨_,_,i',j',pr',ok⟩ := (read p d).mp (meet d db p ((pp p).mpr ⟨i,im,j,jm,pr⟩))
  obtain ⟨rfl,rfl⟩ := J.injective pr pr'
  exact ok

include Z in
theorem gh_slice_finite_domain {w D U m V F : M.Domain}
    (hw : M.IsOmega w) (base : FilterZF.Base_d (ℳ:=M) D U) (mw : M.mem m w)
    (domain : ∀ i, M.mem i m → ∃ B, M.mem B U ∧
      ∀ d, M.mem d B → GhSliceDomainAt (M:=M) V F d i) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∀ i, M.mem i m → GhSliceDomainAt (M:=M) V F d i := by
  obtainₛ P,un := ⟪m ∪ D⟫
  obtainₛ E,_rel,read := ⟪i,d ∈ P | GhSliceDomainAt(V,F,d,i)⟫ using J
  have mf : Finite_d J w m := ⟨m,mw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩
  have each i (im : M.mem i m) : ∃ B, M.mem B U ∧ ∀ d, M.mem d B → Rd_entry_d i d E := by
    obtain ⟨B,bu,law⟩ := domain i im
    exact ⟨B,bu,fun d db => (read i d).mpr ⟨(un i).mpr (.inl im),
      (un d).mpr (.inr (base.bounds B bu d db)),law d db⟩⟩
  obtain ⟨B,bu,common⟩ := gh_diagonal_finite_relation_meet Z hw base mf each
  exact ⟨B,bu,fun d db i im => ((read i d).mp (common d db i im)).2.2⟩

/-- The new word need not literally contain the chosen challenge
representative. A row with the same quotient address suffices on a
large set, including when the address was already in the old word. -/
theorem gh_slice_challenge_large {U κ m H F A q c a : M.Domain}
    (ff : Fn0_d m H F) (cq : Rd_entry_d c a q)
    (represent : ∀ i f b, Rd_entry_d i f F → Rd_entry_d i b A → Rd_entry_d f b q)
    (kernel : ∀ f g b v, Rd_entry_d f b q → Rd_entry_d g v q → (b=v ↔ Rp_eq_d κ U f g))
    (listed : ∃ i, M.mem i m ∧ Rd_entry_d i a A) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∃ x, Rd_entry_d d x c ∧ GhSlicePair (M:=M) m F A d x a := by
  obtain ⟨i,im,ia⟩ := listed
  obtain ⟨f,_,if'⟩ := ff.2.1 i im
  obtain ⟨B,bu,law⟩ := (kernel c f a a cq (represent i f a if' ia)).mp rfl
  refine ⟨B,bu,fun d db => ?_⟩
  obtain ⟨x,_,dc,df⟩ := law d db
  exact ⟨x,dc,i,im,⟨f,if',df⟩,ia⟩

set_predicate GhSliceGlobalRel / ghSliceGlobalRel_m (G k a b) in M :=
  ⟪∃ R, rd_entry0_sat_l(k,R,G) ∧ rd_entry0_sat_l(a,b,R)⟫

set_predicate GhSliceLocalRel / ghSliceLocalRel_m (L d k x y) in M :=
  ⟪∃ p R, kpair0_sat_l(p,d,k) ∧ rd_entry0_sat_l(p,R,L) ∧ rd_entry0_sat_l(x,y,R)⟫

structure GhFiniteDiagonalReply (n X Y G L d h : M.Domain) : Prop where
  function : M.IsSetFunction J h
  injective : M.IsSetInjective J h
  domain : ∀ x a, Rd_entry_d x a h → M.mem x Y ∧ M.mem a X
  atomic : ∀ k, M.mem k n → ∀ x y a b, Rd_entry_d x a h → Rd_entry_d y b h →
    (GhSliceGlobalRel (M:=M) G k a b ↔ GhSliceLocalRel (M:=M) L d k x y)

include Z in
private theorem gh_slice_global_atom_read {A G m X k i j a b : M.Domain}
    (af : Fn0_d m X A) (ia : Rd_entry_d i a A) (jb : Rd_entry_d j b A) :
    GhSliceGlobalAtom (M:=M) A G k i j ↔ GhSliceGlobalRel (M:=M) G k a b := by
  constructor
  · rintro ⟨u,v,R,iu,jv,kr,uv⟩
    have ea := (fn0_function_l K af).1.2 i u a iu ia
    have eb := (fn0_function_l K af).1.2 j v b jv jb
    exact ⟨R,kr,ea ▸ eb ▸ uv⟩
  · rintro ⟨R,kr,ab⟩
    exact ⟨a,b,R,ia,jb,kr,ab⟩

include Z in
private theorem gh_slice_local_atom_read {F L m H D κ d k i j x y : M.Domain}
    (ff : Fn0_d m H F) (ranks : ∀ f, M.mem f H → Fn0_d D κ f)
    (ix : GhSliceCoordinate (M:=M) F d i x) (jy : GhSliceCoordinate (M:=M) F d j y) :
    GhSliceLocalAtom (M:=M) F L d k i j ↔ GhSliceLocalRel (M:=M) L d k x y := by
  constructor
  · rintro ⟨u,v,p,R,iu,jv,pr,pr',uv⟩
    have ex := gh_slice_coordinate_unique Z ff ranks iu ix
    have ey := gh_slice_coordinate_unique Z ff ranks jv jy
    exact ⟨p,R,pr,pr',ex ▸ ey ▸ uv⟩
  · rintro ⟨p,R,pr,pr',xy⟩
    exact ⟨x,y,p,R,ix,jy,pr,pr',xy⟩

include Z in
theorem gh_slice_finite_reply_of_agreement {D H κ YSpace V m n X F A G L d Y h : M.Domain}
    (ff : Fn0_d m H F) (af : Fn0_d m X A) (vf : Fn0_d D YSpace V)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f) (dY : Rd_entry_d d Y V)
    (hr : M.IsSetRelation J h)
    (read : ∀ x a, Rd_entry_d x a h ↔ GhSlicePair (M:=M) m F A d x a)
    (domain : ∀ i, M.mem i m → GhSliceDomainAt (M:=M) V F d i)
    (equal : ∀ i, M.mem i m → ∀ j, M.mem j m →
      (GhSliceAddressEq (M:=M) A i j ↔ GhSliceValueEq (M:=M) F d i j))
    (atom : ∀ k, M.mem k n → ∀ i, M.mem i m → ∀ j, M.mem j m →
      (GhSliceGlobalAtom (M:=M) A G k i j ↔ GhSliceLocalAtom (M:=M) F L d k i j)) :
    GhFiniteDiagonalReply Z n X Y G L d h := by
  refine ⟨⟨hr,?_⟩,?_,?_,?_⟩
  · intro x a b xa xb
    obtain ⟨i,im,ix,ia⟩ := (read x a).mp xa
    obtain ⟨j,jm,jx,jb⟩ := (read x b).mp xb
    obtain ⟨c,ic,jc⟩ := (equal i im j jm).mpr ⟨x,ix,jx⟩
    exact ((fn0_function_l K af).1.2 i a c ia ic).trans ((fn0_function_l K af).1.2 j c b jc jb)
  · intro x y a xa ya
    obtain ⟨i,im,ix,ia⟩ := (read x a).mp xa
    obtain ⟨j,jm,jy,ja⟩ := (read y a).mp ya
    obtain ⟨u,iu,ju⟩ := (equal i im j jm).mp ⟨a,ia,ja⟩
    exact (gh_slice_coordinate_unique Z ff ranks ix iu).trans (gh_slice_coordinate_unique Z ff ranks ju jy)
  · intro x a xa
    obtain ⟨i,im,ix,ia⟩ := (read x a).mp xa
    obtain ⟨Y',v,dY',iv,vy⟩ := domain i im
    have eY := (fn0_function_l K vf).1.2 d Y' Y dY' dY
    have ev := gh_slice_coordinate_unique Z ff ranks iv ix
    exact ⟨eY ▸ ev ▸ vy,(af.bound_l ia).2⟩
  · intro k kn x y a b xa yb
    obtain ⟨i,im,ix,ia⟩ := (read x a).mp xa
    obtain ⟨j,jm,jy,jb⟩ := (read y b).mp yb
    exact (gh_slice_global_atom_read Z af ia jb).symm.trans
      ((atom k kn i im j jm).trans (gh_slice_local_atom_read Z ff ranks ix jy))

private theorem gh_slice_pair_extend {A₀ F₀ m₀ A F m d x a : M.Domain}
    (size : M.MemberSubset m₀ m) (afr : M.MemberSubset A₀ A) (ffr : M.MemberSubset F₀ F)
    (old : GhSlicePair (M:=M) m₀ F₀ A₀ d x a) : GhSlicePair (M:=M) m F A d x a := by
  obtain ⟨i,im,⟨f,⟨p,pif,pF⟩,dx⟩,⟨q,qia,qA⟩⟩ := old
  exact ⟨i,size i im,⟨f,⟨p,pif,ffr p pF⟩,dx⟩,⟨q,qia,afr q qA⟩⟩

include Z in
/-- The extended word, which lists the challenge address and the scheduled
outputs, gives on a *single* large set an actual legal reply: the same
finite map is injective, extends the old diagonal map, covers the challenge
and every scheduled output, and preserves and reflects the prescribed atoms.
Building the extended word itself and supplying the quotient's atomic law
are separate steps. -/
theorem gh_slice_legal_reply_large {w D U m₀ F₀ A₀ n m H κ X YSpace V F A G L q c a O : M.Domain}
    (hw : M.IsOmega w) (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (nw : M.mem n w) (mw : M.mem m w)
    (ff : Fn0_d m H F) (af : Fn0_d m X A) (vf : Fn0_d D YSpace V)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f)
    (represent : ∀ i f b, Rd_entry_d i f F → Rd_entry_d i b A → Rd_entry_d f b q)
    (kernel : ∀ f g b v, Rd_entry_d f b q → Rd_entry_d g v q → (b=v ↔ Rp_eq_d κ U f g))
    (domain : ∀ i, M.mem i m → ∃ B, M.mem B U ∧ ∀ d, M.mem d B → GhSliceDomainAt (M:=M) V F d i)
    (atom : ∀ k, M.mem k n → ∀ i, M.mem i m → ∀ j, M.mem j m →
      (GhSliceGlobalAtom (M:=M) A G k i j ↔ ∃ B, M.mem B U ∧
        ∀ d, M.mem d B → GhSliceLocalAtom (M:=M) F L d k i j))
    (len : M.MemberSubset m₀ m) (oldF : M.MemberSubset F₀ F) (oldA : M.MemberSubset A₀ A)
    (cq : Rd_entry_d c a q) (listed : ∃ i, M.mem i m ∧ Rd_entry_d i a A)
    (outputs : ∀ b, M.mem b O → ∃ i, M.mem i m ∧ Rd_entry_d i b A) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∃ Y h, Rd_entry_d d Y V ∧
      GhFiniteDiagonalReply Z n X Y G L d h ∧
      (∀ x b, Rd_entry_d x b h ↔ GhSlicePair (M:=M) m F A d x b) ∧
      (∀ x b, GhSlicePair (M:=M) m₀ F₀ A₀ d x b → Rd_entry_d x b h) ∧
      (∃ x, Rd_entry_d d x c ∧ Rd_entry_d x a h) ∧
      (∀ b, M.mem b O → ∃ x, Rd_entry_d x b h) := by
  let base := ultra.1.base_l
  obtain ⟨B,bu,db⟩ := gh_slice_finite_domain Z hw base mw domain
  obtain ⟨C,cu,eq⟩ := gh_slice_finite_equality Z hw ultra mw (fun i im j jm =>
    gh_slice_address_eq_large Z ff af ranks represent kernel im jm)
  obtain ⟨E,eu,at'⟩ := gh_diagonal_finite_atom_agreement Z hw ultra nw mw atom
  obtain ⟨I,iu,ic⟩ := gh_slice_challenge_large ff cq represent kernel listed
  obtain ⟨A',au,ab,ac⟩ := base.meet B C bu cu
  obtain ⟨B',bu',be',bi'⟩ := base.meet E I eu iu
  obtain ⟨W,wu,wa,wb⟩ := base.meet A' B' au bu'
  refine ⟨W,wu,fun d dw => ?_⟩
  have dd := base.bounds W wu d dw
  obtain ⟨Y,_,dY⟩ := vf.2.1 d dd
  obtain ⟨h,hr,read⟩ := gh_slice_graph_exists Z (d:=d) ff af ranks
  have good := gh_slice_finite_reply_of_agreement Z ff af vf ranks dY hr read
    (db d (ab d (wa d dw))) (eq d (ac d (wa d dw))) (at' d (be' d (wb d dw)))
  refine ⟨Y,h,dY,good,read,fun x b p => (read x b).mpr (gh_slice_pair_extend len oldA oldF p),?_,?_⟩
  · obtain ⟨x,dc,hit⟩ := ic d (bi' d (wb d dw))
    exact ⟨x,dc,(read x a).mpr hit⟩
  · intro b bo
    obtain ⟨i,im,ib⟩ := outputs b bo
    obtain ⟨f,fh,if'⟩ := ff.2.1 i im
    obtain ⟨x,_,dx⟩ := (ranks f fh).2.1 d dd
    exact ⟨x,(read x b).mpr ⟨i,im,⟨f,if',dx⟩,ib⟩⟩

#print axioms gh_slice_graph_exists
#print axioms gh_slice_finite_equality
#print axioms gh_slice_finite_domain
#print axioms gh_slice_challenge_large
#print axioms gh_slice_legal_reply_large
end UltimateL.Intro.RankMarker
