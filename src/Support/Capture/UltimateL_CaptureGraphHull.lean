import UltimateL_CaptureCofinal
import UltimateL_CaptureLower

/-!
# Computing the high hull by single-argument graph evaluation

For every value definable over X∪Y, pack its finite Y parameters into
a single t ∈ Y, then cut out a relation g inside a rank window containing
(t,z). The old elementary set X contains g, and g has value z at t.
The converse uses just the first-order formula for graph membership.
Thus an actual set of the ambient model realizes the external definable
closure, without reifying the model's nonstandard formula codes.
-/
namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

variable {θ δ b E F V S m₀ : M.Domain}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)
local notation "pairs(" Z ")" => kp_pair_l (ZF.modelsKP Z)


set_predicate GraphValue / graphValueCode (A X Y z) in M :=
  ⟪∃ g ∈ X, ∃ t ∈ Y, rd_entry0_sat_l(t,z,g) ∧
    ∀ y ∈ A, rd_entry0_sat_l(t,y,g) → Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

theorem graphValue_definable (K : M.Models KP) (tr : M.TransitiveSet A) (xa : Sub M X A)
    (ya : Sub M Y A) (un : M.IsUnionOfTwo U X Y) (za : M.mem z A)
    (h : GraphValue A X Y z) : definableIn M r A U z := by
  obtain ⟨g,gx,t,ty,edge,unique⟩ := h
  have gu := (un _).mpr (Or.inl gx)
  have tu := (un _).mpr (Or.inr ty)
  refine ⟨2,edgeF,push t (fun _ => g),push_mem tu (fun _ => gu),
    za,(edgeSat K tr (ya _ ty) (xa _ gx) za).mpr edge,?_⟩
  intro y hy sat
  exact unique y hy ((edgeSat K tr (ya _ ty) (xa _ gx) hy).mp sat)

theorem definable_graphValue (Z : M.Models ZF) (rank : V_d pairs(Z) θ A)
    (lim : M.IsLimitOrdinal θ) (ex : Elem M rd(W) A X)
    (ya : Sub M Y A) (ne : ∃ t, M.mem t Y) (pair : PairClosed M Y)
    (un : M.IsUnionOfTwo U X Y) (win : Windows M X A A)
    (defn : definableIn M rd(W) A U z) : M.mem z A ∧ GraphValue A X Y z := by
  have ta := v_transitive_l _ rank
  obtain ⟨_,defP,za,pz,uniq⟩ := Presented.dclValue defn
  obtain ⟨t,ht,Q,q,eval⟩ := Packed.ofUnion (ZF.modelsKP Z) ta ya ne pair un defP
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total t z
  have ptr := ZF.v_kpair_mem_l Z lim rank (ya _ ht) za hp
  obtain ⟨D,dx,pd,window⟩ := win _ ptr
  let slots : Fin 2 → Fin 3 := push 0 (fun _ => 1)
  have rel := ((q.reindex slots).conj (Presented.ofSat (.ordered 2 0 1))).ex.ex
  obtain ⟨g,gx,ga,hg⟩ := restrictedSet Z ta (Sub.refl _ _) ex dx window rel
  refine ⟨za,g,gx,t,ht,⟨p,hp,?_⟩,?_⟩
  · apply (hg p).mpr
    refine ⟨pd,z,za,t,ya _ ht,?_,(sat_ordered ta _ 2 0 1 ptr).mpr hp⟩
    have eq : (fun i => push t (push z (fun _ : Fin 1 => p)) (slots i)) =
        push t (fun _ : Fin 1 => z) := by
      funext i
      exact Fin.cases rfl (fun j => by simp only [slots,push_succ]; rfl) i
    rw [eq,eval]
    exact pz
  rintro x xa ⟨u,hu,ug⟩
  have ua := ta _ ga _ ug
  obtain ⟨_,b,_,v,_,qv,hv⟩ := (hg u).mp ug
  have hvb : KPair_d M u v b := (sat_ordered ta _ 2 0 1 ua).mp hv
  obtain ⟨rfl,rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hu hvb
  have eq : (fun i => push t (push x (fun _ : Fin 1 => u)) (slots i)) =
      push t (fun _ : Fin 1 => x) := by
    funext i
    exact Fin.cases rfl (fun j => by simp only [slots,push_succ]; rfl) i
  exact uniq x xa ((eval (fun _ => x)).mp (eq ▸ qv))

/-- Internal set existence via an ordinary bounded formula. -/
theorem graphDcl_exists (Z : M.Models ZF) (rank : V_d pairs(Z) θ A)
    (lim : M.IsLimitOrdinal θ) (ex : Elem M rd(W) A X)
    (ya : Sub M Y A) (ne : ∃ t, M.mem t Y) (pair : PairClosed M Y)
    (un : M.IsUnionOfTwo U X Y) (win : Windows M X A A) :
    ∃ H, Dcl M rd(W) A U H := by
  obtainₛ H, h := ⟪z ∈ A | GraphValue(A,X,Y,z)⟫ using pairs(Z)
  refine ⟨H,fun z => (h z).trans ⟨?_,definable_graphValue Z rank lim ex ya ne pair un win⟩⟩
  exact fun t => graphValue_definable (ZF.modelsKP Z) (v_transitive_l _ rank) ex.1 ya un t.1 t.2

variable (zfC : M.Models ZFC) {θ : M.Domain} {kind : Kind} {names : List M.Domain}
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfC))

/-- The smallness proof does not rely on definable Skolem choices:
the minimal definable hull is a subset of an arbitrary small Skolem hull. -/
theorem graph_hull (hw : M.IsOmega ω) 
    (above : M.mem ω κ) (card : M.IsCardinal I₀ κ)
    (rank : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (rel : M.IsSetRelationOn I₀ W A) (wo : M.IsSetCodedWellOrder I₀ W A)
    (hx : XCond I₀ kind ω κ rd(W) A names X)
    (sy : Small I₀ kind ω κ Y) (ya : Sub M Y A) (ne : ∃ t, M.mem t Y)
    (pair : PairClosed M Y) (win : Windows M X A A) :
    ∃ U H, M.IsUnionOfTwo U X Y ∧ Dcl M rd(W) A U H ∧ Sub M X H ∧ Sub M Y H ∧
      XCond I₀ kind ω κ rd(W) A names H := by
  let Z := ZFC.models_zf_l zfC
  have tr := v_transitive_l I₀ rank
  have wa := relation_subset Z lim rank rel
  obtain ⟨α,ha⟩ := lim.2.1
  have aa := ZF.v_ordinal_mem_l I₀ Z rank ha
  obtain ⟨u,ux,_⟩ := (tarskiVaught M rd(W) A X hx.1.1).mp hx.1
    (.eq 0 0 : Form 1) (fun _ => α) (fun j => j.elim0) ⟨α,aa,by rw [Sat]⟩
  obtain ⟨U,un⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) X Y
  have ua : Sub M U A := fun x h => ((un x).mp h).elim (hx.1.1 x) (ya x)
  obtain ⟨H,d⟩ := graphDcl_exists Z rank lim hx.1 ya ne pair un win
  have xh : Sub M X H := fun v hv => d.base ua _ ((un _).mpr (Or.inl hv))
  have yh : Sub M Y H := fun v hv => d.base ua _ ((un _).mpr (Or.inr hv))
  obtain ⟨_,_,_,_,sk,_⟩ := skolem_exists I₀ zfC hw tr ⟨α,aa⟩ wa
  obtain ⟨P,seed,cond⟩ := sk.seed zfC hw above card hx sy ya
  have up : Sub M U P := fun v hv => ((un v).mp hv).elim (seed.1 v) (seed.2.1 v)
  exact ⟨U,H,un,d,xh,yh,d.elementary Z wo,fun v h => xh v (hx.2.1 v h),
    cond.2.2.mono Z (d.minimal cond.1 up)⟩

end UltimateL.CaptureModel
