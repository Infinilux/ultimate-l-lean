import UltimateL_WoodinGHClubQuotient
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalDescent
import YesMetaZFC.SetTheory.CountableChoice

/-! # Canonical ordinal labels independent of the choice of charts

At a given level only the measure and the word space matter. The graph
of the quotient and its range are unique. Equality of two labels thus
implies agreement on a large set even when their presentations were
constructed in different finite prefixes. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ D U G δ q H γ r n P f g a b : M.Domain}

theorem gh_quotient_unique (left : Rq_ordinal_quotient_d Z D κ U G δ q)
    (right : Rq_ordinal_quotient_d Z D κ U H γ r) :
    G = H ∧ δ = γ ∧ q = r := by
  obtain rfl := Z.1.eq_of_same_members G H fun x => (left.space x).trans (right.space x).symm
  obtainₛ L,read := ⟪x ∈ δ | ∃ h ∈ G, ∃ y, rd_entry0_sat_l(h,x,q) ∧
    rd_entry0_sat_l(h,y,r) ∧ ¬ GhEqual(x,y)⟫
  have same {h x y} (hx : Rd_entry_d h x q) (hy : Rd_entry_d h y r) : x = y := by
    apply Classical.byContradiction
    intro neq
    obtain ⟨z,zl,least⟩ := KP.mem_minimal_exists_d K ⟨x,(read x).mpr
      ⟨left.function.output_mem_of_pairMember hx,h,left.function.input_mem_of_pairMember hx,y,hx,hy,neq⟩⟩
    obtain ⟨zd,t,_,w,tz,tw,diff⟩ := (read z).mp zl
    have cmp {s u v} (su : Rd_entry_d s u q) (sv : Rd_entry_d s v r) :
        M.mem u z ↔ M.mem v w := (left.read s t u z su tz).2.trans (right.read s t v w sv tw).2.symm
    have below {s u v} (su : Rd_entry_d s u q) (sv : Rd_entry_d s v r) (uz : M.mem u z) :
        u = v := Classical.byContradiction fun ne => least u ((read u).mpr
      ⟨left.ordinal.transitive z zd u uz,s,left.function.input_mem_of_pairMember su,v,su,sv,ne⟩) uz
    apply diff
    apply Z.1.eq_of_same_members
    intro u
    constructor
    · intro uz
      obtain ⟨s,sg,su⟩ := left.onto u (left.ordinal.transitive z zd u uz)
      obtain ⟨v,_,sv⟩ := right.function.2.2 s sg
      exact (below su sv uz).symm ▸ (cmp su sv).mp uz
    · intro uw
      obtain ⟨s,sg,su⟩ := right.onto u (right.ordinal.transitive w (right.function.output_mem_of_pairMember tw) u uw)
      obtain ⟨v,_,sv⟩ := left.function.2.2 s sg
      have vz := (cmp sv su).mpr uw
      exact (below sv su vz) ▸ vz
  have eq := (fn0_of_function_l K left.function).ext_l Z.1 (fn0_of_function_l K right.function) (by
    intro h hg
    obtain ⟨x,_,hx⟩ := left.function.2.2 h hg
    obtain ⟨y,_,hy⟩ := right.function.2.2 h hg
    exact ⟨x,hx,(same hx hy).symm ▸ hy⟩)
  subst r
  refine ⟨rfl,Z.1.eq_of_same_members δ γ fun x => ⟨?_,?_⟩,rfl⟩
  · intro xd
    obtain ⟨_,_,hx⟩ := left.onto x xd
    exact right.function.output_mem_of_pairMember hx
  · intro xg
    obtain ⟨_,_,hx⟩ := right.onto x xg
    exact left.function.output_mem_of_pairMember hx

set_predicate GhLabel / ghLabel_m (n P κ U f a) in M using Z, Z.1 :=
  ⟪∃ D G δ q, Rq_words_d(n,P,D) ∧ rq_ordinal_spec_sat_l(D,κ,U,G,δ,q) ∧ rd_entry0_sat_l(f,a,q)⟫

theorem gh_label_read (words : Rq_words_d n P D)
    (chart : Rq_ordinal_quotient_d Z D κ U G δ q) :
    GhLabel (M := M) n P κ U f a ↔ Rd_entry_d f a q := by
  refine ⟨?_,fun fa => ⟨D,G,δ,q,words,(rq_ordinal_spec_l Z).mpr chart,fa⟩⟩
  rintro ⟨X,H,γ,r,xs,spec,fa⟩
  obtain rfl := Z.1.eq_of_same_members D X fun x => (words x).trans (xs x).symm
  exact (gh_quotient_unique Z chart ((rq_ordinal_spec_l Z).mp spec)).2.2.symm ▸ fa

include Z in
theorem gh_label_function (label : GhLabel (M := M) n P κ U f a) :
    ∃ D, Rq_words_d n P D ∧ Fn0_d D κ f := by
  obtain ⟨D,G,δ,q,words,spec,fa⟩ := label
  have chart := (rq_ordinal_spec_l Z).mp spec
  exact ⟨D,words,fn0_of_function_l K ((chart.space f).mp (chart.function.input_mem_of_pairMember fa))⟩

include Z in
theorem gh_label_agree (left : GhLabel (M := M) n P κ U f a)
    (right : GhLabel (M := M) n P κ U g a) :
    ∃ A, M.mem A U ∧ ∀ v, M.mem v A → ∃ i, M.mem i κ ∧ Rd_entry_d v i f ∧ Rd_entry_d v i g := by
  obtain ⟨D,G,δ,q,words,spec,fa⟩ := left
  have chart := (rq_ordinal_spec_l Z).mp spec
  exact (chart.read f g a a fa ((gh_label_read Z words chart).mp right)).1.mp rfl

theorem gh_countable_collect {k} (hw : M.IsOmega ω) (dc : Dc_d J ω)
    (φ : BinarySchema k) (ρ : Env M k) (total : ∀ i, M.mem i ω → ∃ x, φ.denote ρ i x) :
    ∃ Y F, Fn0_d ω Y F ∧ ∀ i x, Rd_entry_d i x F → φ.denote ρ i x := by
  obtain ⟨Y,collect⟩ := ZF.collection_exists_d Z φ ρ ω total
  obtainₛ A,h := ⟪ω ∪ Y⟫
  obtain ⟨R,_,law⟩ := ZF.exists_setRelationOn_of_denote Z J φ ρ A
  obtain ⟨F,ff,read⟩ := dc_uniformize_l Z hw dc (X := Y) (R := R) (by
    intro i iw
    obtain ⟨x,xy,hx⟩ := collect i iw
    exact ⟨x,xy,(law i x).mpr ⟨(h i).mpr (.inl iw),(h x).mpr (.inr xy),hx⟩⟩)
  exact ⟨Y,F,ff,fun i x ix => ((law i x).mp (read i x ix)).2.2⟩


set_predicate GhLabelDrop / ghLabelDrop_m (n m P κ U V a b) in M using Z, Z.1 :=
  ⟪∃ f g B, GhLabel(n,P,κ,U,f,a) ∧ GhLabel(m,P,κ,V,g,b) ∧ B ∈ V ∧
    ∀ v ∈ B, Rq_drop_at_d(n,P,κ,f,g,v)⟫

include Z in
theorem gh_label_drop_congr {m V : M.Domain} (proj : Rq_project_at_d P n m U V)
    (us : ∀ X, Rq_words_d n P X → IsFilter_d (ℳ := M) X U)
    (vs : ∀ Y, Rq_words_d m P Y → IsFilter_d (ℳ := M) Y V)
    (drop : GhLabelDrop (M := M) n m P κ U V a b)
    (fa : GhLabel n P κ U f a) (gb : GhLabel m P κ V g b) :
    ∃ B, M.mem B V ∧ ∀ v, M.mem v B → Rq_drop_at_d n P κ f g v := by
  obtain ⟨X,Y,xs,ys,pull⟩ := proj
  have u := us X xs
  have v := vs Y ys
  obtain ⟨h,k,B,ha,kb,bv,lt⟩ := drop
  obtain ⟨A,au,same⟩ := gh_label_agree Z ha fa
  obtain ⟨C,cv,same'⟩ := gh_label_agree Z kb gb
  obtain ⟨L,law,al⟩ := pull A (u.1 A au)
  obtain ⟨D,dv,db,dc⟩ := v.2.2.2 B C bv cv
  obtain ⟨E,ev,ed,el⟩ := v.2.2.2 D L dv (al.mp au)
  obtain ⟨X',xs',hf⟩ := gh_label_function Z ha
  obtain ⟨Y',ys',kf⟩ := gh_label_function Z kb
  refine ⟨E,ev,?_⟩
  intro t te
  obtain ⟨ty,r,ra,rt⟩ := (law t).mp (el t te)
  obtain ⟨s,sf,st,x,xk,y,yk,sx,ty',yx⟩ := lt t (db t (ed t te))
  have rf := (xs r).mp (u.1 A au r ra)
  have tf := (fn0_function_l K ((ys t).mp ty)).1
  obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K sf) tf).mpr st).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K rf) tf).mpr rt)
  obtain ⟨x',_,sx',sf'⟩ := same s ra
  obtain ⟨y',_,ty'',tg⟩ := same' t (dc t (ed t te))
  obtain rfl := (fn0_function_l K hf).1.2 s x x' sx sx'
  obtain rfl := (fn0_function_l K kf).1.2 t y y' ty' ty''
  exact ⟨s,sf,st,x,xk,y,yk,sf',tg,yx⟩

#print axioms gh_quotient_unique
#print axioms gh_label_read
#print axioms gh_label_function
#print axioms gh_label_agree
#print axioms gh_countable_collect
#print axioms gh_label_drop_congr
end UltimateL.Intro.RankMarker
