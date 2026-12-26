import RouteAChartUpdate
import YesMetaZFC.Model.SetTheory.DependentChoice
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate NamedP / namedP_m (R F y) in M :=
  ⟪∃ r ∈ R, rd_entry0_sat_l(r,y,F)⟫
set_predicate Advance / advance_m (R F F' G d) in M :=
  ⟪(∀ y, NamedP(R,F,y) → NamedP(R,F',y)) ∧
    (∀ x y p, NamedP(R,F,x) → NamedP(R,F,y) → kpair0_sat_l(p,x,y) → NamedP(R,F',p)) ∧
    (∀ x r a y, NamedP(R,F,x) → r ∈ R → kpair0_sat_l(a,x,r) → rd_entry0_sat_l(a,y,G) → NamedP(R,F',y)) ∧
    NamedP(R,F',d)⟫
set_predicate StageEdge / stageEdge_m (w R V T D a b) in M :=
  ⟪∃ i ∈ w, ∃ j ∈ w, ∃ F ∈ V, ∃ F' ∈ V, ∃ G d,
    kpair0_sat_l(a,i,F) ∧ kpair0_sat_l(b,j,F') ∧ Formula.satisfies_isSuccessor_iff(j,i) ∧
    rd_entry0_sat_l(i,G,T) ∧ rd_entry0_sat_l(i,d,D) ∧ Advance(R,F,F',G,d)⟫

private theorem coords {D p x y : M.Domain} (t : M.TransitiveSet D) (pd : M.mem p D)
    (pp : KPair_d M p x y) : M.mem x D ∧ M.mem y D := by
  obtain ⟨a,b,aa,bb,pb⟩ := pp
  exact ⟨t a (t p pd a ((pb a).mpr (.inl rfl))) x ((aa x).mpr rfl),
    t b (t p pd b ((pb b).mpr (.inr rfl))) y ((bb y).mpr (.inr rfl))⟩

/-- A fixed genuine internally indexed task G and d has unboundedly many
appearance times in the fair first-coordinate schedule. No standardness. -/
theorem fair_times {w f g i n : M.Domain} (hw : M.IsOmega w) (idx : Kc_index_d J w f g)
    (iw : M.mem i w) (nw : M.mem n w) :
    ∃ s, M.mem s w ∧ M.mem n s ∧ Rd_entry_d s i f := by
  obtain ⟨m,nm,mw⟩ := hw.1.2 n nw
  have ow := hw.isOrdinal K
  obtain ⟨s,pp⟩ := oc_pair_exists_l J Z (ow.mem iw) (ow.mem mw)
  exact ⟨s,oc_pair_natural_l J Z hw iw mw pp,oc_pair_right_bound_l J Z hw iw mw pp n nm.predecessor_mem,
    ((idx.read s i m).mpr ⟨iw,mw,pp⟩).1⟩

/-- Given internally set-coded lists T,D of actual response tasks and
constants, build a real chart run over the model's OWN omega. This uses
only DC in N, never DC in U. The local deliverable is enough, since
the four relevant effects form one concrete first-order relation. -/
theorem dc_chart_sequence {β S U w R f g z o k l T D F₀ : M.Domain}
    (lim : M.IsLimitOrdinal β) (ts : M.TransitiveSet S) (up : Ja_d S β U)
    (wl : M.IsLimitOrdinal w) (wb : M.mem w β)
    (cross : ∀ B, M.mem B U → ∀ i, M.mem i β → ∃ Y, M.mem Y U ∧ Ja_value_d B i Y)
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (empty : ∀ t, ¬M.mem t z) (zu : M.mem z U) (ou : M.mem o U) (ku : M.mem k U)
    (lw : M.mem l w) (kw : M.mem k w) (ow : M.mem o w) (zw : M.mem z w)
    (zo : z≠o) (kz : k≠z) (ko : k≠o) (lz : l≠z) (lo : l≠o) (lk : l≠k)
    (wu : M.mem w U) (ru : M.mem R U) (fu : M.mem f U) (gu : M.mem g U)
    (tt : M.IsSetFunctionFromTo J T w U) (dt : M.IsSetFunctionFromTo J D w U)
    (scope : ∀ i, M.mem i w → ∀ G, Rd_entry_d i G T → ∃ C, M.mem C U ∧
      ∀ A, M.IsCartesianProduct J A C R → M.IsSetFunctionFromTo J G A C)
    (F₀u : M.mem F₀ U) (f₀ : M.IsSetFunctionFromTo J F₀ R U) (r0 : M.Domain) (r0R : M.mem r0 R) :
    ∃ Q, M.IsSetFunctionFromTo J Q w U ∧ Rd_entry_d z F₀ Q ∧
      (∀ i F, Rd_entry_d i F Q → M.IsSetFunctionFromTo J F R U) ∧
      ∀ i j F F' G d, M.SuccessorOf j i → Rd_entry_d i F Q → Rd_entry_d j F' Q →
        Rd_entry_d i G T → Rd_entry_d i d D → Advance R F F' G d := by
  let ut := ja_transitive_l S (ZF.models_kpi_l Z) ts up.2
  obtainₛ V,vr := ⟪F ∈ U | Fn0_d(R,U,F)⟫
  obtain ⟨W,wr⟩ := ZF.exists_cartesianProduct Z J w V
  obtainₛ Ed,edrel,er := ⟪a,b ∈ W | StageEdge(w,R,V,T,D,a,b)⟫ using J
  have localstep {i F} (iw : M.mem i w) (fv : M.mem F V) :
      ∃ F' G d, M.mem F' V ∧ Rd_entry_d i G T ∧ Rd_entry_d i d D ∧ Advance R F F' G d := by
    obtain ⟨G,Gu,ig⟩ := tt.2.2 _ iw
    obtain ⟨d,du,id'⟩ := dt.2.2 _ iw
    obtain ⟨C,cu,scope'⟩ := scope i iw G ig
    obtain ⟨Fu,ff'⟩ := (vr F).mp fv
    have ff := fn0_function_l K ff'
    obtain ⟨E,eu,et,rd,inside⟩ := local_envelope Z lim ts up wl wb cross [C,F,d] (by
      intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with h|h|h <;> rw [h] <;> assumption)
    have ce := inside C (by simp)
    have fe := inside F (by simp)
    have de := inside d (by simp)
    have enFn : M.IsSetFunctionFromTo J F R E := ⟨ff.1,ff.2.1,fun r rr => by
      obtain ⟨y,_,p,hp,pg⟩ := ff.2.2 r rr
      exact ⟨y,(coords et (et F fe p pg) hp).2,p,hp,pg⟩⟩
    obtain ⟨F',f'u,f'f,h⟩ := moving_chart_update Z lim ts up real idx zu ou ku lw kw ow zw zo kz ko lz lo lk
      wu ru fu gu cu eu Gu Fu du de rd (et C ce) scope' enFn r0 r0R
    have wide : M.IsSetFunctionFromTo J F' R U := ⟨f'f.1,f'f.2.1,fun r rr => by
      obtain ⟨y,ye,ry⟩ := f'f.2.2 r rr; exact ⟨y,ut E eu y ye,ry⟩⟩
    exact ⟨F',G,d,(vr F').mpr ⟨f'u,fn0_of_function_l K wide⟩,ig,id',h⟩
  have serial a (aw : M.mem a W) : ∃ b, M.mem b W ∧ Rd_entry_d a b Ed := by
    obtain ⟨i,iw,F,fv,pa⟩ := (wr a).mp aw
    obtain ⟨j,sj,jw⟩ := real.1.1.2 i iw
    obtain ⟨F',G,d,fv',ig,id',h⟩ := localstep iw fv
    obtain ⟨b,pb⟩ := J.total j F'
    have bw := (wr b).mpr ⟨j,jw,F',fv',pb⟩
    exact ⟨b,bw,(er a b).mpr ⟨aw,bw,i,iw,j,jw,F,fv,F',fv',G,d,pa,pb,sj,ig,id',h⟩⟩
  have f₀v := (vr F₀).mpr ⟨F₀u,fn0_of_function_l K f₀⟩
  obtain ⟨a,pa⟩ := J.total z F₀
  obtain ⟨P,pf,pzero,pstep⟩ := dc W Ed a ((wr a).mpr ⟨z,zw,F₀,f₀v,pa⟩) serial
  have syn : ∀ i, M.mem i w → ∀ a', Rd_entry_d i a' P → ∃ F, M.mem F V ∧ KPair_d M a' i F := by
    apply real.1.induction (fun i => ∀ p, Rd_entry_d i p P → ∃ F, M.mem F V ∧ KPair_d M p i F)
    · obtainₛ H,hh := ⟪i ∈ w | ∀ p, rd_entry0_sat_l(i,p,P) →
        ∃ F ∈ V, kpair0_sat_l(p,i,F)⟫
      exact ⟨H,hh⟩
    · intro e he p ep
      obtain rfl : e = z := Z.1.eq_of_same_members _ _ (fun t => iff_of_false (he t) (empty t))
      obtain rfl := pf.1.2 e p a ep (pzero e he)
      exact ⟨F₀,f₀v,pa⟩
    · intro i iw ih j sj b jb
      obtain ⟨a',_,ia⟩ := pf.2.2 i iw
      obtain ⟨F,_,ip⟩ := ih a' ia
      obtain ⟨_,_,i',_,j',_,F',_,F'',fv'',G,d,p1,p2,sj',_⟩ :=
        (er a' b).mp (pstep i j a' b sj ia jb)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ip p1
      have e : j' = j := Z.1.eq_of_same_members _ _ (fun t => (sj' t).trans (sj t).symm)
      exact ⟨F'',fv'',e ▸ p2⟩
  obtainₛ (point) Q,qf,qr := ⟪i ∈ w ↦ F ∈ V | ∃ p ∈ W,
    rd_entry0_sat_l(i,p,P) ∧ kpair0_sat_l(p,i,F)⟫ using J
  case value =>
    intro i iw
    obtain ⟨p,pw,ip⟩ := pf.2.2 i iw
    obtain ⟨F,fv,pp⟩ := syn i iw p ip
    refine ⟨F,fv,⟨p,pw,ip,pp⟩,?_⟩
    rintro G ⟨p',_,ip',gg⟩
    obtain rfl := pf.1.2 i p p' ip ip'
    exact (kpair_injective_l M pp gg).2
  refine ⟨Q,⟨qf.1,qf.2.1,fun i iw => by
    obtain ⟨F,fv,iq⟩ := qf.2.2 i iw; exact ⟨F,((vr F).mp fv).1,iq⟩⟩,
    (qr z F₀).mpr ⟨zw,a,(wr a).mpr ⟨z,zw,F₀,f₀v,pa⟩,pzero z empty,pa⟩,
    fun i F iq => fn0_function_l K ((vr F).mp (qf.output_mem_of_pairMember iq)).2,?_⟩
  intro i j F F' G d sj iF jF ig id'
  obtain ⟨_,a',_,ia,pa'⟩ := (qr i F).mp iF
  obtain ⟨_,b,_,jb,pb⟩ := (qr j F').mp jF
  obtain ⟨_,_,i',_,j',_,H,_,H',_,G',d',ph,ph',_,ig',id'',h⟩ :=
    (er a' b).mp (pstep i j a' b sj ia jb)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa' ph
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pb ph'
  obtain rfl := tt.1.2 i G G' ig ig'
  obtain rfl := dt.1.2 i d d' id' id''
  exact h
#print axioms fair_times
#print axioms dc_chart_sequence
end UltimateL.RouteA
