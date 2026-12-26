import UltimateL_WoodinGHLarsonDegreeCollection
import UltimateL_WoodinGHLarsonRelabelFormula

/-! The actual numbered coordinate output can be collected with one
relative formula. Its six projections are the move ordinal, condition
ordinal, order, dense-row function, name, and inverse condition map.
The last is used to form the point-incidence relation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonAtlasTuple / ghLarsonAtlasTuple_m (t A P Q B N ep) in M :=
  ⟪∃ a b c d, kpair0_sat_l(t,A,a) ∧ kpair0_sat_l(a,P,b) ∧ kpair0_sat_l(b,Q,c) ∧
    kpair0_sat_l(c,B,d) ∧ kpair0_sat_l(d,N,ep)⟫

include Z in
theorem gh_larson_atlas_tuple_exists (A P Q B N ep : M.Domain) :
    ∃ t, GhLarsonAtlasTuple (M:=M) t A P Q B N ep := by
  obtain ⟨d,dp⟩ := J.total N ep
  obtain ⟨c,cp⟩ := J.total B d
  obtain ⟨b,bp⟩ := J.total Q c
  obtain ⟨a,ap⟩ := J.total P b
  obtain ⟨t,tp⟩ := J.total A a
  exact ⟨t,a,b,c,d,tp,ap,bp,cp,dp⟩

include Z in
theorem gh_larson_atlas_tuple_inj {t A P Q B N ep A' P' Q' B' N' ep' : M.Domain}
    (l : GhLarsonAtlasTuple (M:=M) t A P Q B N ep)
    (r : GhLarsonAtlasTuple (M:=M) t A' P' Q' B' N' ep') :
    A=A' ∧ P=P' ∧ Q=Q' ∧ B=B' ∧ N=N' ∧ ep=ep' := by
  obtain ⟨a,b,c,d,tp,ap,bp,cp,dp⟩ := l
  obtain ⟨a',b',c',d',tp',ap',bp',cp',dp'⟩ := r
  obtain ⟨rfl,rfl⟩ := J.injective tp tp'
  obtain ⟨rfl,rfl⟩ := J.injective ap ap'
  obtain ⟨rfl,rfl⟩ := J.injective bp bp'
  obtain ⟨rfl,rfl⟩ := J.injective cp cp'
  obtain ⟨rfl,rfl⟩ := J.injective dp dp'
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

include Z in
theorem gh_larson_atlas_tuple_unique {t t' A P Q B N ep : M.Domain}
    (l : GhLarsonAtlasTuple (M:=M) t A P Q B N ep)
    (r : GhLarsonAtlasTuple (M:=M) t' A P Q B N ep) : t=t' := by
  obtain ⟨a,b,c,d,tp,ap,bp,cp,dp⟩ := l
  obtain ⟨a',b',c',d',tp',ap',bp',cp',dp'⟩ := r
  obtain rfl := J.unique dp dp'
  obtain rfl := J.unique cp cp'
  obtain rfl := J.unique bp bp'
  obtain rfl := J.unique ap ap'
  exact J.unique tp tp'

set_predicate GhLarsonAtlasOutput / ghLarsonAtlasOutput_m (α β Q B τ ep er t) in M :=
  ⟪∃ A U V N, (∀ i, i ∈ A ↔ i ∈ α ∨ i ∈ β) ∧
    GhLarsonOrdinalCodeNative(α,Q,B,τ,ep,er,U,V,N) ∧ GhLarsonAtlasTuple(t,A,α,U,V,N,ep)⟫

include Z in
theorem gh_larson_atlas_output_unique {α β Q B τ ep er t t' : M.Domain}
    (l : GhLarsonAtlasOutput (M:=M) α β Q B τ ep er t)
    (r : GhLarsonAtlasOutput (M:=M) α β Q B τ ep er t') : t=t' := by
  obtain ⟨A,U,V,N,a,code,tl⟩ := l
  obtain ⟨A',U',V',N',a',code',tr⟩ := r
  obtain rfl := Z.1.eq_of_same_members A A' fun i => (a i).trans (a' i).symm
  obtain ⟨rfl,rfl,rfl⟩ := gh_larson_ordinal_code_native_unique Z code code'
  exact gh_larson_atlas_tuple_unique Z tl tr

include Z in
theorem gh_larson_atlas_output_exists
    {w α β P S Q B τ ep er : M.Domain}
    (pf : Fn0_d α P ep) (rf : Fn0_d β S er) (bf : M.IsSetFunction J B)
    (bd : M.IsDomainOf J S B)
    (digits : ∀ p n m, GhLarsonNamePair τ p n m → M.mem n w ∧ M.mem m w) :
    ∃ t, GhLarsonAtlasOutput (M:=M) α β Q B τ ep er t ∧
      ∀ t', GhLarsonAtlasOutput (M:=M) α β Q B τ ep er t' → t'=t := by
  obtain ⟨U,V,N,data,_,_,_⟩ := gh_larson_ordinal_code_native_exists Z pf rf bf bd digits
  obtainₛ A,aA := ⟪α ∪ β⟫
  obtain ⟨t,pack⟩ := gh_larson_atlas_tuple_exists Z A α U V N ep
  have out : GhLarsonAtlasOutput (M:=M) α β Q B τ ep er t := ⟨A,U,V,N,aA,data,pack⟩
  exact ⟨t,out,fun _ h => gh_larson_atlas_output_unique Z h out⟩

variable (j : Fin 6) in
set_predicate GhLarsonAtlasAt / ghLarsonAtlasAt_m (T d y) in M :=
  ⟪∃ t, rd_entry0_sat_l(d,t,T) ∧ ∃ v : 6,
    GhLarsonAtlasTuple(t,v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] ) ∧
      Formula.satisfies_extensionalEq_iff_eq(y,v[⌜ j ⌝ₛ])⟫

noncomputable def ghLarsonAtlasAtSchema (j : Fin 6) : BinarySchema 1 :=
  ⟨closedₛ ghLarsonAtlasAt_m j (.bound 2) (.bound 1) .newest⟩

include Z in
theorem gh_larson_atlas_at_schema (j : Fin 6) (T d x : M.Domain) :
    (ghLarsonAtlasAtSchema j).denote ⟨fun _ => T,fun _ => T⟩ d x ↔
      GhLarsonAtlasAt j T d x := by
  simp only [ghLarsonAtlasAtSchema,schema_eval]
  exact ghLarsonAtlasAt_sat_l j Z.1 _ _ _ _

include Z in
private theorem larson_atlas_tuple_vec_unique {t : M.Domain} (a b : Fin 6 → M.Domain)
    (pa : GhLarsonAtlasTuple (M:=M) t (a 0) (a 1) (a 2) (a 3) (a 4) (a 5))
    (pb : GhLarsonAtlasTuple (M:=M) t (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)) :
    a=b := by
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅⟩ := gh_larson_atlas_tuple_inj Z pa pb
  funext i
  exact Fin.cases e₀ (Fin.cases e₁ (Fin.cases e₂ (Fin.cases e₃ (Fin.cases e₄
    (Fin.cases e₅ (fun j => j.elim0)))))) i

include Z in
theorem gh_larson_atlas_field_collect
    {D Y T : M.Domain} (tf : Fn0_d D Y T)
    (pack : ∀ d t, Rd_entry_d d t T → ∃ v : Fin 6 → M.Domain,
      GhLarsonAtlasTuple (M:=M) t (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
    (i : Fin 6) :
    ∃ W F, Fn0_d D W F ∧ ∀ d x, Rd_entry_d d x F ↔ M.mem d D ∧ GhLarsonAtlasAt i T d x := by
  let φ := ghLarsonAtlasAtSchema i
  let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  have all d (dd : M.mem d D) : ∃ x, φ.denote ρ d x := by
    obtain ⟨t,_,td⟩ := tf.2.1 d dd
    obtain ⟨v,pv⟩ := pack d t td
    exact ⟨v i,(gh_larson_atlas_at_schema Z i T d (v i)).mpr ⟨t,td,v,pv,rfl⟩⟩
  have uni d (_ : M.mem d D) x y (dx : φ.denote ρ d x) (dy : φ.denote ρ d y) : x=y := by
    obtain ⟨t,dt,v,pv,rfl⟩ := (gh_larson_atlas_at_schema Z i T d x).mp dx
    obtain ⟨u,du,v',pv',rfl⟩ := (gh_larson_atlas_at_schema Z i T d y).mp dy
    obtain rfl := (fn0_function_l K tf).1.2 d t u dt du
    obtain rfl := larson_atlas_tuple_vec_unique Z _ _ pv pv'
    rfl
  obtain ⟨W,range⟩ := ZF.collection_exists_d Z φ ρ D all
  obtain ⟨F,ff,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ (target:=W) all uni
    (fun d x dd dx => by
      obtain ⟨y,yW,dy⟩ := range d dd
      exact (uni d dd x y dx dy).symm ▸ yW)
  exact ⟨W,F,fn0_of_function_l K ff,fun d x =>
    (read d x).trans (and_congr_right fun _ => gh_larson_atlas_at_schema Z i T d x)⟩

#print axioms gh_larson_atlas_output_exists
#print axioms gh_larson_atlas_field_collect

def GhLarsonAtlasField (D T W F : M.Domain) (i : Fin 6) : Prop :=
  Fn0_d D W F ∧ ∀ d x, Rd_entry_d d x F ↔ M.mem d D ∧ GhLarsonAtlasAt i T d x

include Z in
/-- Collect the single authentic code on each degree, then project its
six actual fields. This fits the five-chart input to the atom encoder
without ever selecting representatives for the degrees. -/
theorem gh_larson_collect_degree_atlas {n} (φ : UnarySchema n) (ρ : Env M n)
    {S R D : M.Domain}
    (each : ∀ d, M.mem d D → ∃ x A, M.mem x R ∧ GhSDegree S R x d ∧ Seed (M:=M) S x A ∧
      ∃ t, (ghLarsonAtClassSchema φ).denote ρ A t ∧
        (∀ s, (ghLarsonAtClassSchema φ).denote ρ A s → s=t) ∧
        ∃ v : Fin 6 → M.Domain, GhLarsonAtlasTuple (M:=M) t (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) :
    ∃ Y T VSpace PSpace QSpace BSpace TSpace ESpace V PL QL BL TL EL,
      Fn0_d D Y T ∧ (∀ d t, Rd_entry_d d t T ↔ M.mem d D ∧ GhLarsonDegreeValue φ ρ S R d t) ∧
      GhLarsonAtlasField D T VSpace V 0 ∧ GhLarsonAtlasField D T PSpace PL 1 ∧
      GhLarsonAtlasField D T QSpace QL 2 ∧ GhLarsonAtlasField D T BSpace BL 3 ∧
      GhLarsonAtlasField D T TSpace TL 4 ∧ GhLarsonAtlasField D T ESpace EL 5 ∧
      ∀ d A P Q B N ep,
        Rd_entry_d d A V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
        Rd_entry_d d B BL → Rd_entry_d d N TL → Rd_entry_d d ep EL →
        ∃ t, Rd_entry_d d t T ∧ GhLarsonAtlasTuple (M:=M) t A P Q B N ep := by
  have each' d (dd : M.mem d D) : ∃ x A,
      M.mem x R ∧ GhSDegree S R x d ∧ Seed (M:=M) S x A ∧
        ∃ t, (ghLarsonAtClassSchema φ).denote ρ A t ∧
          ∀ s, (ghLarsonAtClassSchema φ).denote ρ A s → s=t := by
    obtain ⟨x,A,xr,dx,seed,t,h,uni,_⟩ := each d dd
    exact ⟨x,A,xr,dx,seed,t,h,uni⟩
  obtain ⟨Y,T,tf,read⟩ := gh_larson_collect_degree_values Z φ ρ each'
  have packed d t (dt : Rd_entry_d d t T) : ∃ v : Fin 6 → M.Domain,
      GhLarsonAtlasTuple (M:=M) t (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
    obtain ⟨dd,val⟩ := (read d t).mp dt
    obtain ⟨x,A,xr,dx,seed,t',_,uni,data⟩ := each d dd
    exact (uni t ((gh_larson_degree_value_iff Z φ ρ xr dx seed).mp val)).symm ▸ data
  have get i : ∃ W F, GhLarsonAtlasField D T W F i := gh_larson_atlas_field_collect Z tf packed i
  obtain ⟨VSpace,V,f₀⟩ := get 0
  obtain ⟨PSpace,PL,f₁⟩ := get 1
  obtain ⟨QSpace,QL,f₂⟩ := get 2
  obtain ⟨BSpace,BL,f₃⟩ := get 3
  obtain ⟨TSpace,TL,f₄⟩ := get 4
  obtain ⟨ESpace,EL,f₅⟩ := get 5
  refine ⟨Y,T,VSpace,PSpace,QSpace,BSpace,TSpace,ESpace,V,PL,QL,BL,TL,EL,tf,read,f₀,f₁,f₂,f₃,f₄,f₅,?_⟩
  intro d A P Q B N ep dA dP dQ dB dN de
  obtain ⟨t,_,dt⟩ := tf.2.1 d (f₀.1.bound_l dA).1
  obtain ⟨v,pv⟩ := packed d t dt
  have proj (i : Fin 6) {W f z} (fi : GhLarsonAtlasField D T W f i) (fz : Rd_entry_d d z f) : z=v i :=
    (fn0_function_l K fi.1).1.2 d z (v i) fz
      ((fi.2 d (v i)).mpr ⟨(tf.bound_l dt).1,t,dt,v,pv,rfl⟩)
  exact ⟨t,dt,proj 0 f₀ dA ▸ proj 1 f₁ dP ▸ proj 2 f₂ dQ ▸ proj 3 f₃ dB ▸
    proj 4 f₄ dN ▸ proj 5 f₅ de ▸ pv⟩

#print axioms gh_larson_collect_degree_atlas

end UltimateL.Intro.RankMarker
