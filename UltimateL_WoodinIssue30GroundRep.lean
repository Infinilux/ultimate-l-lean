import UltimateL_WoodinIssue30ComparePoint
/-!
# Steel 6.6: arbitrary condition-domain representatives, not just full powers

The small image contains every value from an arbitrary selected
condition. Conversely each value of the image has a representative
on a selected full countable power. These use exactly the same X.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {x y i j : M.Domain}

structure GroundRep (C : M.Models ZFC) (w V X U a f : M.Domain) : Prop where
  chosen : Selected C w V X a
  union : M.IsUnionOf U a
  inGraph : M.mem f X
  fn : M.IsSetFunction I f
  domain : M.IsDomainOf I a f

namespace GroundRep
variable (u : GroundRep C w V X U a f)
include u

theorem value : ∃ x, Eval (M:=M) U f X x := by
  obtain ⟨t,ta,tr⟩ := u.chosen.trace u.union
  obtain ⟨x,h⟩ := (u.domain t).mp ta
  exact ⟨x,t,tr,h⟩

theorem unique (e : Eval (M:=M) U f X x) (e' : Eval (M:=M) U f X y) : x = y := by
  obtain ⟨s,st,v⟩ := e
  obtain ⟨t,tt,w⟩ := e'
  obtain rfl := st.unique_l Z.1 tt
  exact u.fn.2 s x y v w

theorem actual (v : GroundRep C w V X W d g)
    (ex : Eval (M:=M) U f X x) (ey : Eval (M:=M) W g X y)
    (hp : Selected C w V X P) (pa : Ft_le_d (M:=M) P a) (pd : Ft_le_d (M:=M) P d)
    (test : At (M:=M) i j U W f g P) : Verdict (M:=M) i j x y := by
  obtain ⟨R,t,un,tr,tp⟩ := hp.2.2
  obtain ⟨x',y',⟨s,st,fs⟩,⟨q,qt,gq⟩,ok⟩ := test t tp
  have su := (ft_le_read_l Z.1 un u.union pa).1
  have sw := (ft_le_read_l Z.1 un v.union pd).1
  obtain rfl := u.unique ex ⟨s,tr.comp_l su st,fs⟩
  obtain rfl := v.unique ey ⟨q,tr.comp_l sw qt,gq⟩
  exact ok

end GroundRep

namespace Prepared
variable (p : Prepared C w Λ V θ H b χ L B X)
include p

theorem arbitrary (map : MapOn X Φ π) (q : ∀ r ∈ filterQuestions, r ∈ Φ)
    (image : Image C w Λ H X Y) (ey : Bh_elem_d I w H Y) (xy : M.MemberSubset X Y)
    (r : GroundRep C w V X U a f) (ev : Eval (M:=M) U f X x) : M.mem x Y := by
  have qs : ∀ r ∈ asks support, r ∈ Φ := fun r h => q r (by simp [filterQuestions,h])
  have qb : ∀ r ∈ asks bounds, r ∈ Φ := fun r h => q r (by simp [filterQuestions,h])
  have ux := map.support_mem qs Z.1 r.chosen.1 r.union
  have uv := ft_support_rank_l I Z p.rank r.chosen.2.1.1.1 r.union
  obtain ⟨γ,R,gl,gx,rank,_,_,ur,_⟩ := p.common_rank map qb ux ux uv uv
  obtain ⟨s,st⟩ := sp_inter_exists_l k R X
  have sy := p.image_seed image gl gx rank st
  obtain ⟨t,tt,val⟩ := ev
  have th := v_subset_mem_l I p.layer.rank ((p.trace U).mp ux).2
    (show M.MemberSubset t U from fun z hz => ((tt z).mp hz).2)
  have ty := intersection C p.omega (v_transitive_l I p.layer.rank) ey
    (xy U ux) sy th (st.restrict_l ur tt)
  obtainₛ D, ran := ⟪ranₛ(f)⟫ using I via r.fn,r.domain
  have fn : M.IsSetFunctionFromTo I f a D := by
    refine ⟨r.fn,r.domain,?_⟩
    intro t h
    obtain ⟨z,e⟩ := (r.domain t).mp h
    exact ⟨z,(ran z).mpr ⟨t,e⟩,e⟩
  obtain ⟨c,R₀,d,Q,model,sub,el⟩ := ey
  exact mh_function_value_mem_l Z p.omega (v_transitive_l I p.layer.rank) model sub el
    (xy f r.inGraph) ty (fn0_of_function_l k fn) val

theorem represented (image : Image C w Λ H X Y) (xy : M.mem x Y) :
    ∃ U a f, GroundRep C w V X U a f ∧ Eval (M:=M) U f X x := by
  obtain ⟨γ,gl,gx,W,D,t,rank,part,trace,f,fx,fn,v⟩ := (image x).mp xy
  obtain ⟨W',D',r,h,_,dx⟩ := p.supports γ gl gx
  obtain rfl := ZF.v_unique_l I Z rank r
  obtain rfl := part_unique part h
  have cond := count_part p.omega p.limit p.rank (ZF.v_mem_l I Z rank p.rank gl) part
  obtain ⟨S,a,j,stat⟩ := cs_all_exists_l I C p.omega W
  obtain rfl := Z.1.eq_of_same_members a D (fun z => (j z).trans (part z).symm)
  have union := stat.1.union_l I Z p.omega
  have sel : Selected C w V X a := ⟨dx,cond,W,t,union,trace,point_in p.point.2.1 part trace⟩
  have graph := fn0_function_l k fn
  exact ⟨W,a,f,⟨sel,union,fx,graph.1,graph.2.1⟩,t,trace,v⟩

end Prepared
#print axioms GroundRep.actual
#print axioms Prepared.arbitrary
#print axioms Prepared.represented
end UltimateL.Intro.WeakCollapse.Steel66
