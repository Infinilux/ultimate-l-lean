import UltimateL_CaptureDcl
import UltimateL_CaptureRestricted
import UltimateL_PrelimNamed
import UltimateL_UnionElementary

/-!
# One-parameter restrictions of definable operations (Lemma 2.12)

The input s is kept as a single variable, even if repeated in the
defining formula. A graph must be functional on *every* input, not
merely at s, because it will be used for simultaneous measure-one
avoidance. We therefore discard inputs with ambiguous outputs.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {A W S E X Y U H s z θ : M.Domain}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

/-- A formula over X ∪ {s} becomes a binary relation over X.
The first variable denotes the input, the second the output. -/
theorem free_singleton (sx : M.mem S X) (un : M.IsUnionOfTwo U X Y)
    (sg : M.IsSingletonOf Y s) (defn : definableIn M r A U z) :
    ∃ P : M.Domain → M.Domain → Prop,
      Presented M r A X (fun v : Fin 2 → M.Domain => P (v 0) (v 1)) ∧
      P s z ∧ ∀ y, M.mem y A → P s y → y = z := by
  classical
  obtain ⟨k,φ,a,ha,_,hz,uniq⟩ := defn
  let b : Fin k → M.Domain := fun i => if a i = s then S else a i
  let args (x : M.Domain) : Fin k → M.Domain := fun i => if a i = s then x else a i
  have old (i : Fin k) : M.mem (b i) X := by
    by_cases h : a i = s
    · simpa only [b,ite_eq_left h] using sx
    · simpa only [b,ite_eq_right h] using ((un _).mp (ha i)).resolve_right
        (fun t => h ((sg _).mp t))
  have base : args s = a := by
    funext i
    simp only [args]
    split <;> simp_all only
  refine ⟨fun x y => Sat M r A φ (push y (args x)),⟨k,b,old,?_⟩,
    by simpa only [base] using hz, by simpa only [base] using uniq⟩
  intro m σ τ
  let f : Fin (k+1) → Fin m := push (σ 1) (fun i => if a i = s then σ 0 else τ i)
  refine ⟨renameF φ f, fun v hv => ?_⟩
  rw [renameSat]
  apply iff_of_eq
  apply congrArg (Sat M r A φ)
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  by_cases h : a j = s <;> simp only [f,push_succ,args,h,ite_true,ite_false,hv,b]

def FunctionalPart (M : Structure.{u}) (A : M.Domain)
    (P : M.Domain → M.Domain → Prop) (x y : M.Domain) : Prop :=
  P x y ∧ ∀ w, M.mem w A → P x w → w = y

theorem functional_presented {P : M.Domain → M.Domain → Prop}
    (pr : Presented M r A X (fun v : Fin 2 → M.Domain => P (v 0) (v 1))) :
    Presented M r A X (fun v : Fin 2 → M.Domain => FunctionalPart M A P (v 0) (v 1)) := by
  let slots : Fin 2 → Fin 3 := push 1 (fun _ => 0)
  have pair := (pr.reindex slots).conj (Presented.ofSat (.neg (.eq 0 2)))
  apply (pr.conj pair.ex.neg).congr
  intro v
  constructor
  · rintro ⟨h,unique⟩
    exact ⟨h, fun w hw p => Classical.byContradiction (fun bad => unique ⟨w,hw,p,bad⟩)⟩
  · rintro ⟨h,unique⟩
    exact ⟨h,fun ⟨w,hw,p,bad⟩ => bad (unique w hw p)⟩

/-- A bounded unary relation defines its actual separation as an
element in the same ambient rank. The bounding set B itself need not
be a parameter of X. -/
theorem definable_restriction (Z : M.Models ZF) (ta : M.TransitiveSet A)
    {B : M.Domain} (ba : M.mem B A)
    (window : ∀ g, Sub M g B → M.mem g A)
    {P : (Fin 1 → M.Domain) → Prop} (pr : Presented M rd(W) A X P)
    (bound : ∀ p, M.mem p A → P (fun _ => p) → M.mem p B) :
    ∃ g, definableIn M rd(W) A X g ∧ ∀ p, M.mem p g ↔ M.mem p A ∧ P (fun _ => p) := by
  obtain ⟨g,hg⟩ := pr.separate Z B
  have ga := window g (fun p h => ((hg p).mp h).1)
  have read (p) : M.mem p g ↔ M.mem p A ∧ P (fun _ => p) :=
    (hg p).trans ⟨fun ⟨pb,h⟩ => ⟨ta B ba p pb,h⟩,fun ⟨pa,h⟩ => ⟨bound p pa h,h⟩⟩
  have mem : Presented M rd(W) A X (fun v : Fin 2 → M.Domain => M.mem (v 0) (v 1)) :=
    Presented.ofSat (M := M) (r := rd(W)) (A := A) (X := X) (.mem 0 1 : Form 2)
  have code := (mem.equiv (pr.reindex (fun _ => 0))).all
  refine ⟨g,code.unique_value ga ?_ ?_,read⟩
  · intro p pa
    exact (read p).trans (and_iff_right pa)
  · intro z za eq
    apply Z.1.eq_of_same_members
    intro p
    by_cases h : M.mem p A
    · exact (eq p h).trans ((read p).trans (and_iff_right h)).symm
    · exact ⟨fun pz => (h (ta _ za p pz)).elim,fun pg => (h (ta _ ga p pg)).elim⟩


variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- We construct an actual old set coding a partial function.
Only S and E have to belong to X; neither the product nor its power
set has to be named in the algebra. -/
theorem singleton_graph (rank : V_d I θ A) (lim : M.IsLimitOrdinal θ)
    (ex : Elem M rd(W) A X) (sx : M.mem S X) (ex' : M.mem E X)
    (ss : M.mem s S) (ze : M.mem z E) (un : M.IsUnionOfTwo U X Y)
    (sg : M.IsSingletonOf Y s) (defn : definableIn M rd(W) A U z) :
    ∃ f, definableIn M rd(W) A X f ∧ M.IsSetFunction I f ∧ M.PairMember I s z f := by
  obtain ⟨P, pr, pz, uniq⟩ := free_singleton sx un sg defn
  let slots : Fin 2 → Fin 3 := push 0 (fun _ => 1)
  have rel := (((Presented.member sx (0 : Fin 3)).conj (Presented.member ex' 1)).conj
    (((functional_presented pr).reindex slots).conj (Presented.ofSat (.ordered 2 0 1)))).ex.ex
  obtainₛ B,prod := ⟪S × E⟫ using I
  have ba := ZF.v_product_mem_l I Z rank lim (ex.1 _ sx) (ex.1 _ ex') prod
  have ta := v_transitive_l I rank
  obtain ⟨g,dg,read⟩ := definable_restriction Z ta ba
    (fun g sub => v_subset_mem_l I rank ba sub) rel (by
      rintro p pa ⟨y,_,t,_,⟨ts,ye⟩,_,pair⟩
      exact (prod p).mpr ⟨t,ts,y,ye,(sat_ordered ta _ 2 0 1 pa).mp pair⟩)
  have pull (p) (pg : M.mem p g) :
      ∃ t y, M.mem y A ∧ FunctionalPart M A P t y ∧ KPair_d M p t y := by
    obtain ⟨pa,y,ya,t,_,_,part,pair⟩ := (read p).mp pg
    exact ⟨t,y,ya,part,(sat_ordered ta _ 2 0 1 pa).mp pair⟩
  have valid {t y} (ty : M.PairMember I t y g) : M.mem y A ∧ FunctionalPart M A P t y := by
    obtain ⟨p, tp, pg⟩ := ty
    obtain ⟨u,v,hv,part,pair⟩ := pull p pg
    obtain ⟨rfl,rfl⟩ := (I).injective tp pair
    exact ⟨hv,part⟩
  refine ⟨g,dg,⟨?_,?_⟩,?_⟩
  · intro p pg
    obtain ⟨t,y,_,_,pair⟩ := pull p pg
    exact ⟨t,y,pair⟩
  · intro t y w ty tw
    exact (valid tw).2.2 y (valid ty).1 (valid ty).2.1
  · obtain ⟨p,pair⟩ := (I).total s z
    have pa := ta B ba p ((prod p).mpr ⟨s,ss,z,ze,pair⟩)
    exact ⟨p,pair,(read p).mpr ⟨pa,z,ta E (ex.1 _ ex') z ze,s,ta S (ex.1 _ sx) s ss,
      ⟨ss,ze⟩,⟨pz,uniq⟩,(sat_ordered ta _ 2 0 1 pa).mpr pair⟩⟩

end UltimateL.CoveringInternal

