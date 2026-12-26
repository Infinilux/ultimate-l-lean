import UltimateL_WoodinGHMartinRealRouting
import YesMetaZFC.SetTheory.Descriptive.Demand.MapIteration

/-! From a ranked binary partition, H^i ∘ L gives an actual countable
partition. All i range over the model's omega, without induction over host
naturals. Strict rank growth on H proves exhaustion, not just disjointness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable (kp : M.Models KP) in
set_predicate GhMartinCounted / ghMartinCounted_m (w X L H i x y) in M using (kp_pair_l kp) :=
  ⟪∃ u, rd_entry0_sat_l(x,u,L) ∧ Iv_d(w,X,H,u,i,y)⟫

variable {w X L H N : M.Domain} (hw : M.IsOmega w)
  (left : M.IsSetInjectionFromTo J L X X) (right : M.IsSetInjectionFromTo J H X X)
  (apart : ∀ x z y, Rd_entry_d x y L → ¬ Rd_entry_d z y H)
  (all : ∀ y, M.mem y X → ∃ x, M.mem x X ∧ (Rd_entry_d x y L ∨ Rd_entry_d x y H))
  (rank : Fn0_d X w N) (growth : ∀ x y a b, Rd_entry_d x y H → Rd_entry_d x a N → Rd_entry_d y b N → M.mem a b)

include hw left right in
private theorem gh_counted_z {z x y : M.Domain} (zero : ∀ i, ¬ M.mem i z) :
    GhMartinCounted K w X L H z x y ↔ Rd_entry_d x y L := by
  refine ⟨fun ⟨u,xu,iter⟩ => ?_,fun xy => ⟨y,xy,?_⟩⟩
  · exact ((iv_zero_l J Z hw right.1 (left.1.output_mem_of_pairMember xu) zero).mp iter).symm ▸ xu
  · exact (iv_zero_l J Z hw right.1 (left.1.output_mem_of_pairMember xy) zero).mpr rfl

include hw right in
private theorem gh_counted_s {i j x y : M.Domain} (iw : M.mem i w) (ji : M.SuccessorOf j i) :
    GhMartinCounted K w X L H j x y ↔ ∃ p, GhMartinCounted K w X L H i x p ∧ Rd_entry_d p y H := by
  constructor
  · rintro ⟨u,xu,iter⟩
    obtain ⟨p,old,py⟩ := (iv_succ_l J Z hw right.1.1 iw ji).mp iter
    exact ⟨p,⟨u,xu,old⟩,py⟩
  · rintro ⟨p,⟨u,xu,old⟩,py⟩
    exact ⟨u,xu,(iv_succ_l J Z hw right.1.1 iw ji).mpr ⟨p,old,py⟩⟩

include hw left right apart in
private theorem gh_counted_distinct :
    ∀ i, M.mem i w → ∀ j, M.mem j w → ∀ x z y,
      GhMartinCounted K w X L H i x y → GhMartinCounted K w X L H j z y → i = j ∧ x = z := by
  apply hw.induction (fun i => ∀ j, M.mem j w → ∀ x z y, GhMartinCounted K w X L H i x y →
    GhMartinCounted K w X L H j z y → i = j ∧ x = z)
  · obtainₛ B,br := ⟪i ∈ w | ∀ j ∈ w, ∀ x z y, GhMartinCounted(w,X,L,H,i,x,y) →
      GhMartinCounted(w,X,L,H,j,z,y) → (i = j ∧ x = z)⟫ using J
    exact ⟨B,br⟩
  · intro o empty j jw x z y p q
    have xy := (gh_counted_z Z hw left right empty).mp p
    by_cases ne : ∃ a, M.mem a j
    · obtain ⟨l,lw,jl⟩ := hw.exists_predecessor_of_mem_of_nonempty Z jw ne
      obtain ⟨u,_,uy⟩ := (gh_counted_s Z hw right lw jl).mp q
      exact (apart x u y xy uy).elim
    · have ez (a) (aj : M.mem a j) := ne ⟨a,aj⟩
      have zy := (gh_counted_z Z hw left right ez).mp q
      exact ⟨Z.1.eq_of_same_members o j (fun a => iff_of_false (empty a) (ez a)),left.2 x z y xy zy⟩
  · intro i iw ih m mi j jw x z y p q
    obtain ⟨v,iv,vy⟩ := (gh_counted_s Z hw right iw mi).mp p
    by_cases ne : ∃ a, M.mem a j
    · obtain ⟨l,lw,jl⟩ := hw.exists_predecessor_of_mem_of_nonempty Z jw ne
      obtain ⟨u,lu,uy⟩ := (gh_counted_s Z hw right lw jl).mp q
      obtain rfl := right.2 v u y vy uy
      obtain ⟨rfl,e⟩ := ih l lw x z v iv lu
      exact ⟨mi.eq Z.1 jl,e⟩
    · exact (apart z v y ((gh_counted_z Z hw left right (fun a aj => ne ⟨a,aj⟩)).mp q) vy).elim

include hw left right all rank growth in
private theorem gh_counted_exhausts (y : M.Domain) (yx : M.mem y X) :
    ∃ i, M.mem i w ∧ ∃ x, M.mem x X ∧ GhMartinCounted K w X L H i x y := by
  obtainₛ B,br := ⟪a ∈ w | ∃ y ∈ X, rd_entry0_sat_l(y,a,N) ∧
    ¬ ∃ i ∈ w, ∃ x ∈ X, GhMartinCounted(w,X,L,H,i,x,y)⟫ using J
  apply Classical.byContradiction
  intro no
  obtain ⟨b,bw,yb⟩ := rank.2.1 y yx
  have fail : ¬ ∃ i, M.mem i w ∧ ∃ x, M.mem x X ∧ GhMartinCounted K w X L H i x y :=
    no
  obtain ⟨a,ab,mn⟩ := KP.mem_minimal_exists_d K ⟨b,(br b).mpr ⟨bw,y,yx,yb,fail⟩⟩
  obtain ⟨_,z,zX,za,never⟩ := (br a).mp ab
  obtain ⟨x,xX,edge⟩ := all z zX
  apply never
  rcases edge with xz|xz
  · obtain ⟨o,empty,ow⟩ := hw.1.1
    exact ⟨o,ow,x,xX,(gh_counted_z Z hw left right empty).mpr xz⟩
  · obtain ⟨b,bw,xb⟩ := rank.2.1 x xX
    have old : ∃ i, M.mem i w ∧ ∃ u, M.mem u X ∧ GhMartinCounted K w X L H i u x :=
      Classical.byContradiction (fun no => mn b ((br b).mpr ⟨bw,x,xX,xb,no⟩) (growth x z b a xz xb za))
    obtain ⟨i,iw,u,uX,iu⟩ := old
    obtain ⟨j,ji,jw⟩ := hw.1.2 i iw
    exact ⟨j,jw,u,uX,(gh_counted_s Z hw right iw ji).mpr ⟨x,iu,xz⟩⟩

include hw left right apart all rank growth in
theorem gh_martin_counted_bijection :
    ∃ P G, M.IsCartesianProduct J P w X ∧ M.IsSetBijectionFromTo J G P X ∧ ∀ i x p y,
      KPair_d M p i x → (Rd_entry_d p y G ↔ M.mem i w ∧ M.mem x X ∧ GhMartinCounted K w X L H i x y) := by
  obtainₛ P,pr := ⟪w × X⟫ using J
  obtainₛ (point) G,gf,gr := ⟪p ∈ P ↦ y ∈ X | ∃ i x, kpair0_sat_l(p,i,x) ∧ GhMartinCounted(w,X,L,H,i,x,y)⟫ using J
  case value =>
    intro p pp
    obtain ⟨i,iw,x,xX,ix⟩ := (pr p).mp pp
    obtain ⟨u,uX,xu⟩ := left.1.2.2 x xX
    obtain ⟨y,iy⟩ := iv_exists_l J Z hw right.1 uX iw
    refine ⟨y,iv_bound_l J iy,⟨i,x,ix,u,xu,iy⟩,?_⟩
    rintro y' ⟨j,z,jz,v,zv,iv⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ix jz
    obtain rfl := left.1.1.2 x u v xu zv
    exact iv_unique_l J Z hw right.1.1 iy iv
  have read (i x p y) (ix : KPair_d M p i x) : Rd_entry_d p y G ↔
      M.mem i w ∧ M.mem x X ∧ GhMartinCounted K w X L H i x y := by
    refine ⟨fun e => ?_,fun ⟨iw,xX,iy⟩ => (gr p y).mpr ⟨(pr p).mpr ⟨i,iw,x,xX,ix⟩,i,x,ix,iy⟩⟩
    obtain ⟨pp,j,z,jz,iy⟩ := (gr p y).mp e
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ix jz
    obtain ⟨j,iw,z,xX,jz⟩ := (pr p).mp pp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ix jz
    exact ⟨iw,xX,iy⟩
  refine ⟨P,G,pr,⟨⟨gf,?_⟩,?_⟩,read⟩
  · intro p q y py qy
    obtain ⟨i,iw,x,_,ix⟩ := (pr p).mp (gf.input_mem_of_pairMember py)
    obtain ⟨j,jw,z,_,jz⟩ := (pr q).mp (gf.input_mem_of_pairMember qy)
    obtain ⟨rfl,rfl⟩ := gh_counted_distinct Z hw left right apart i iw j jw x z y
      ((read i x p y ix).mp py).2.2 ((read j z q y jz).mp qy).2.2
    exact kpair_unique_l M Z.1 ix jz
  · intro y yX
    obtain ⟨i,iw,x,xX,iy⟩ := gh_counted_exhausts Z hw left right all rank growth y yX
    obtain ⟨p,ix⟩ := J.total i x
    exact ⟨p,(pr p).mpr ⟨i,iw,x,xX,ix⟩,(read i x p y ix).mpr ⟨iw,xX,iy⟩⟩

set_predicate GhMartinFirstDigit / ghMartinFirstDigit_m (w D x a) in M :=
  ⟪∃ k t s c, GhMartinCutCode(w,D,x,k,t,s,c,a)⟫

variable {D R : M.Domain}
include Z hw in
private theorem gh_first_digit_unique {x a b : M.Domain} (xf : Fn0_d w w x)
    (ha : GhMartinFirstDigit (M := M) w D x a) (hb : GhMartinFirstDigit (M := M) w D x b) : a = b := by
  obtain ⟨k,t,s,c,cut⟩ := ha
  obtain ⟨l,u,p,q,cut'⟩ := hb
  have e := gh_martin_cut_code.mp cut
  have g := gh_martin_cut_code.mp cut'
  have same := (KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem e.tw) ((hw.isOrdinal K).mem g.tw)).elim id
    (fun h => h.elim (fun tu => (e.child_missing (g.earlier t c tu e.child e.child_prefix)).elim)
      (fun ut => (g.child_missing (e.earlier u q ut g.child g.child_prefix)).elim))
  subst u
  obtain rfl := e.successor.predecessor_eq Z.1 ((hw.isOrdinal K).mem e.kw) g.successor
  obtain ⟨i,ia,ic⟩ := e.digit
  obtain ⟨j,jb,jq⟩ := g.digit
  exact (fn0_function_l K xf).1.2 k a b ⟨i,ia,e.child_prefix i ic⟩ ⟨j,jb,g.child_prefix j jq⟩

variable (real : Baire_d J w R) (fin : Finite_d J w D)
  (words : ∀ s, M.mem s D → ∃ n, M.mem n w ∧ Fn0_d n w s)
  (root : ∀ k s, (∀ b, ¬ M.mem b k) → Fn0_d k w s → M.mem s D)

include real fin words root in
theorem gh_martin_counted_reals :
    ∃ Q F o o' L H P G, Fn0_d D Q F ∧ (∀ s z, Rd_entry_d s z F → GhMartinRouteRow (M := M) w D s z) ∧
      M.IsSetInjectionFromTo J L R R ∧ M.IsSetInjectionFromTo J H R R ∧ (∀ i, ¬ M.mem i o) ∧ (∃ i, M.mem i o') ∧
      (∀ x y, Rd_entry_d x y L ↔ M.mem x R ∧ M.mem y R ∧ GhMartinTransport (M := M) w D F o x y) ∧
      (∀ x y, Rd_entry_d x y H ↔ M.mem x R ∧ M.mem y R ∧ GhMartinTransport (M := M) w D F o' x y) ∧
      M.IsCartesianProduct J P w R ∧ M.IsSetBijectionFromTo J G P R ∧ ∀ i x p y, KPair_d M p i x →
        (Rd_entry_d p y G ↔ M.mem i w ∧ M.mem x R ∧ GhMartinCounted K w R L H i x y) := by
  have hw := real.1
  obtain ⟨Q,F,o,o',L,H,table,rows,empty,ne,left,right,lr,hr,apart,all⟩ :=
    gh_martin_real_partition Z hw fin words root real
  obtainₛ (point) N,nf,nr := ⟪x ∈ R ↦ a ∈ w | GhMartinFirstDigit(w,D,x,a)⟫ using J
  case value =>
    intro x xr
    have xf := fn0_of_function_l K ((real.2 x).mp xr)
    obtain ⟨k,t,s,c,a,e⟩ := gh_martin_first_exit Z hw fin words root xf
    have d : GhMartinFirstDigit (M := M) w D x a := ⟨k,t,s,c,gh_martin_cut_code.mpr e⟩
    exact ⟨a,(e.child.bound_l e.digit).2,d,fun b hb => gh_first_digit_unique Z hw xf d hb⟩
  have growth (x y a b) (xy : Rd_entry_d x y H) (xa : Rd_entry_d x a N) (yb : Rd_entry_d y b N) :
      M.mem a b := by
    obtain ⟨xr,yr,k,t,s,c,a',z,L',H',T,d,v,e,sz,tag,side,ad,_,f⟩ := (hr x y).mp xy
    obtain rfl := gh_first_digit_unique Z hw (fn0_of_function_l K ((real.2 x).mp xr))
      ((nr x a).mp xa).2 ⟨k,t,s,c,e⟩
    obtain rfl := gh_first_digit_unique Z hw (fn0_of_function_l K ((real.2 y).mp yr))
      ((nr y b).mp yb).2 ⟨k,t,s,v,f⟩
    obtain ⟨_,_,_,_,_,_,C,l,h,_,lh,split⟩ := rows s z sz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag lh
    obtain rfl := (side.resolve_left (fun empty' => ne.elim fun i io => empty'.1 i io)).2
    exact ((gh_martin_split_code Z).mp split).low_right a b ad
  obtain ⟨P,G,prod,bij,rd⟩ := gh_martin_counted_bijection Z hw left right apart all (fn0_of_function_l K nf) growth
  exact ⟨Q,F,o,o',L,H,P,G,table,rows,left,right,empty,ne,lr,hr,prod,bij,rd⟩

set_predicate GhMartinAgrees / ghMartinAgrees_m (n x y) in M :=
  ⟪∀ i ∈ n, ∀ b, rd_entry0_sat_l(i,b,x) ↔ rd_entry0_sat_l(i,b,y)⟫

set_predicate GhMartinDigitLe / ghMartinDigitLe_m (x y) in M :=
  ⟪∀ i a b, rd_entry0_sat_l(i,a,x) → rd_entry0_sat_l(i,b,y) →
    (Formula.satisfies_extensionalEq_iff_eq(a,b) ∨ a ∈ b)⟫

include Z hw in
private theorem gh_digit_le_trans {x y z : M.Domain} (xf : Fn0_d w w x) (yf : Fn0_d w w y) (zf : Fn0_d w w z)
    (u : GhMartinDigitLe (M := M) x y) (v : GhMartinDigitLe (M := M) y z) : GhMartinDigitLe (M := M) x z := by
  intro i a c xa zc
  obtain ⟨b,_,yb⟩ := yf.2.1 i (xf.bound_l xa).1
  rcases u i a b xa yb with rfl|ab
  · exact v i a c yb zc
  rcases v i b c yb zc with rfl|bc
  · exact .inr ab
  · exact .inr (((hw.isOrdinal K).mem (zf.bound_l zc).2).transitive b bc a ab)

include Z hw in
private theorem gh_binary_digit_le {D F o x y : M.Domain}
    (rows : ∀ s z, Rd_entry_d s z F → GhMartinRouteRow (M := M) w D s z)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) (p : GhMartinTransport (M := M) w D F o x y) :
    GhMartinDigitLe (M := M) x y := by
  obtain ⟨k,a,b,_,xa,yb,change,ab,_,_⟩ := gh_martin_route_safe Z hw rows p
  intro i c d xc yd
  by_cases ik : i = k
  · subst i
    obtain rfl := (fn0_function_l K xf).1.2 k a c xa xc
    obtain rfl := (fn0_function_l K yf).1.2 k b d yb yd
    exact ab
  · have xd := ((((change i d).mp yd).2).resolve_left (fun h => ik h.1)).2
    exact .inl ((fn0_function_l K xf).1.2 i c d xc xd)

variable {Q F o o' : M.Domain} (table : Fn0_d D Q F)
  (rows : ∀ s z, Rd_entry_d s z F → GhMartinRouteRow (M := M) w D s z)
  (leftR : M.IsSetInjectionFromTo J L R R) (rightR : M.IsSetInjectionFromTo J H R R)
  (lr : ∀ x y, Rd_entry_d x y L → GhMartinTransport (M := M) w D F o x y)
  (hr : ∀ x y, Rd_entry_d x y H → GhMartinTransport (M := M) w D F o' x y)

include real table rows leftR rightR lr hr in
theorem gh_martin_counted_lipschitz {n : M.Domain} (nw : M.mem n w) :
    ∀ i, M.mem i w → ∀ x x' y y', GhMartinCounted K w R L H i x y → GhMartinCounted K w R L H i x' y' →
      GhMartinAgree (M := M) n x x' → GhMartinAgree (M := M) n y y' := by
  have hw := real.1
  have asReal x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  apply hw.induction (fun i => ∀ x x' y y', GhMartinCounted K w R L H i x y → GhMartinCounted K w R L H i x' y' →
    GhMartinAgree (M := M) n x x' → GhMartinAgree (M := M) n y y')
  · obtainₛ B,br := ⟪i ∈ w | ∀ x v y z, GhMartinCounted(w,R,L,H,i,x,y) → GhMartinCounted(w,R,L,H,i,v,z) →
      GhMartinAgrees(n,x,v) → GhMartinAgrees(n,y,z)⟫ using J
    exact ⟨B,br⟩
  · intro z empty x x' y y' p q ag
    have xy := (gh_counted_z Z hw leftR rightR empty).mp p
    have xy' := (gh_counted_z Z hw leftR rightR empty).mp q
    exact gh_martin_route_lipschitz Z hw table rows nw (asReal x (leftR.1.input_mem_of_pairMember xy))
      (asReal x' (leftR.1.input_mem_of_pairMember xy')) ag (lr x y xy) (lr x' y' xy')
  · intro i iw ih j ji x x' y y' p q ag
    obtain ⟨v,p,vy⟩ := (gh_counted_s Z hw rightR iw ji).mp p
    obtain ⟨u,q,uy⟩ := (gh_counted_s Z hw rightR iw ji).mp q
    exact gh_martin_route_lipschitz Z hw table rows nw (asReal v (rightR.1.input_mem_of_pairMember vy))
      (asReal u (rightR.1.input_mem_of_pairMember uy)) (ih x x' v u p q ag) (hr v y vy) (hr u y' uy)

include real rows leftR rightR lr hr in
theorem gh_martin_counted_safe :
    ∀ i, M.mem i w → ∀ x y, GhMartinCounted K w R L H i x y → GhMartinDigitLe (M := M) x y := by
  have hw := real.1
  have asReal x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  apply hw.induction (fun i => ∀ x y, GhMartinCounted K w R L H i x y → GhMartinDigitLe (M := M) x y)
  · obtainₛ B,br := ⟪i ∈ w | ∀ x y, GhMartinCounted(w,R,L,H,i,x,y) → GhMartinDigitLe(x,y)⟫ using J
    exact ⟨B,br⟩
  · intro z empty x y p
    have xy := (gh_counted_z Z hw leftR rightR empty).mp p
    exact gh_binary_digit_le Z hw rows (asReal x (leftR.1.input_mem_of_pairMember xy))
      (asReal y (leftR.1.output_mem_of_pairMember xy)) (lr x y xy)
  · intro i iw ih j ji x y p
    obtain ⟨v,xv,vy⟩ := (gh_counted_s Z hw rightR iw ji).mp p
    have xf := asReal x (leftR.1.input_mem_of_pairMember xv.choose_spec.1)
    have vf := asReal v (rightR.1.input_mem_of_pairMember vy)
    have yf := asReal y (rightR.1.output_mem_of_pairMember vy)
    exact gh_digit_le_trans Z hw xf vf yf (ih x v xv) (gh_binary_digit_le Z hw rows vf yf (hr v y vy))

include real leftR rightR lr hr in
theorem gh_martin_counted_fixes {n v : M.Domain} (nw : M.mem n w) (vn : Fn0_d n w v) (vd : M.mem v D)
    (closed : ∀ p l u, M.mem p D → M.mem l w → Fn0_d l w u → M.MemberSubset u p → M.mem u D) :
    ∀ i, M.mem i w → ∀ x y, GhMartinCounted K w R L H i x y → M.MemberSubset v x → M.MemberSubset v y := by
  have hw := real.1
  have asReal x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  apply hw.induction (fun i => ∀ x y, GhMartinCounted K w R L H i x y → M.MemberSubset v x → M.MemberSubset v y)
  · obtainₛ B,br := ⟪i ∈ w | ∀ x y, GhMartinCounted(w,R,L,H,i,x,y) → v ⊆ x → v ⊆ y⟫ using J
    exact ⟨B,br⟩
  · intro z empty x y p vx
    have xy := (gh_counted_z Z hw leftR rightR empty).mp p
    exact gh_martin_fixes_neighbourhood Z hw (asReal x (leftR.1.input_mem_of_pairMember xy))
      (asReal y (leftR.1.output_mem_of_pairMember xy)) closed nw vn vd vx (lr x y xy)
  · intro i iw ih j ji x y p vx
    obtain ⟨u,xu,uy⟩ := (gh_counted_s Z hw rightR iw ji).mp p
    exact gh_martin_fixes_neighbourhood Z hw (asReal u (rightR.1.input_mem_of_pairMember uy))
      (asReal y (rightR.1.output_mem_of_pairMember uy)) closed nw vn vd (ih x u xu vx) (hr u y uy)

#print axioms gh_martin_counted_lipschitz
#print axioms gh_martin_counted_safe
#print axioms gh_martin_counted_fixes

#print axioms gh_martin_counted_reals

#print axioms gh_martin_counted_bijection
end UltimateL.Intro.RankMarker
