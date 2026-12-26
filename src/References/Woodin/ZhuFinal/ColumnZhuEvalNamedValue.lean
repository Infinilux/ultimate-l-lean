import ColumnZhuEvalOldRank

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 3300000

set_predicate ZhuBoundEdges / zhu_bound_edges_m (K S R) in M :=
  ⟪(∀ p ∈ R,∃ x ∈ S,∃ y ∈ S,kpair0_sat_l(p,x,y)) ∧
    (∀ x ∈ S,∀ y ∈ S,rd_entry0_sat_l(x,y,R) ↔ ∃ b ∈ K,rd_entry0_sat_l(x,b,y))⟫

theorem zhu_bound_edges_delta {n} (K S R : Term n) : (zhu_bound_edges_m K S R).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))))

theorem zhu_bound_edges_iff {K S R : M.Domain} : ZhuBoundEdges K S R↔Nv_edges_d K S R := by
  constructor
  · intro h
    refine ⟨fun p hp=>by obtain ⟨x,_,y,_,pp⟩:=h.1 p hp;exact ⟨x,y,pp⟩,?_⟩
    intro x y
    constructor
    · rintro ⟨p,pp,pr⟩
      obtain ⟨x',xs,y',ys,pp'⟩:=h.1 p pr
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M pp pp'
      exact ⟨xs,ys,(h.2 x xs y ys).mp ⟨p,pp,pr⟩⟩
    · rintro ⟨xs,ys,bb⟩
      exact (h.2 x xs y ys).mpr bb
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨x,y,pp⟩:=h.pairs p hp
      obtain ⟨xs,ys,_⟩:=(h.read x y).mp ⟨p,pp,hp⟩
      exact ⟨x,xs,y,ys,pp⟩
    · intro x xs y ys
      exact (h.read x y).trans ⟨fun h=>h.2.2,fun h=>⟨xs,ys,h⟩⟩

set_predicate ZhuBoundValFrame / zhu_bound_val_frame_m (K S τ y R B F) in M satisfies zhu_bound_val_frame_read :=
  ⟪τ ∈ S ∧ ZhuBoundEdges(K,S,R) ∧ wc_map_sat_l(S,R,B,F) ∧ rd_entry0_sat_l(τ,y,F)⟫

theorem zhu_bound_val_frame_delta {n} (K S τ y R B F : Term n) : (zhu_bound_val_frame_m K S τ y R B F).IsDelta0 :=
  .conj (.mem ..) (.conj (zhu_bound_edges_delta ..) (.conj (wc_map_delta_l ..) (rd_entry0_delta_l ..)))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include CM

theorem zhu_named_value_unique {K S τ y z : M.Domain}
    (a : Nv_value_d K S τ y) (b : Nv_value_d K S τ z) : y=z := by
  obtain ⟨_,R,B,F,re,ev,ty⟩:=a
  obtain ⟨_,R',B',F',re',ev',tz⟩:=b
  have eq : R=R' := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pr
      obtain ⟨x,t,pp⟩:=re.pairs p pr
      obtain ⟨q,qp,qr⟩:=(re'.read x t).mpr ((re.read x t).mp ⟨p,pp,pr⟩)
      exact (kpair_unique_l M Z.1 qp pp) ▸ qr
    · intro pr
      obtain ⟨x,t,pp⟩:=re'.pairs p pr
      obtain ⟨q,qp,qr⟩:=(re.read x t).mpr ((re'.read x t).mp ⟨p,pp,pr⟩)
      exact (kpair_unique_l M Z.1 qp pp) ▸ qr
  subst R'
  obtain ⟨rfl,rfl⟩:=Wc_map_d.graph_unique_l Z ev ev'
  exact ev.function.2.2 τ (ev.function.bound_l ty).1 y (ev.function.bound_l ty).2 z (ev.function.bound_l tz).2 ty tz

/-- Every literal accepted name value for a counted old support lies in
the same higher actual evaluation set containing that support and low
generic. The entire valuation graph is hereditarily small in true Hχ;
its actual witness is reflected, not postulated internally wellfounded. -/
theorem zhu_eval_named_value
    {w χ H E K S τ y : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (kE : M.mem K E) (sE : M.mem S E) (τE : M.mem τ E)
    (count : M.CardinalLessOrEqual I S w)
    (value : Nv_value_d K S τ y) :
    M.mem y E := by
  obtain ⟨τS,R,B,F,ed,ev,ty⟩ := value
  have countB := ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) count
    (fn0_function_l (ZF.modelsKP Z) ev.function)
    ev.onto
  have bH := zhu_counted_transitive_h CM hw above hH ev.transitive countB
  have fH := ZFC.h_relation_l CM hw reg above hH (EH _ sE) bH ev.function.1
  have ebd := zhu_bound_edges_iff.mpr ed
  have rH := ZFC.h_relation_l CM hw reg above hH (EH _ sE) (EH _ sE) ebd.1
  have yH := (ZF.h_transitive_l I Z hH) B bH y (ev.function.bound_l ty).2
  let N := rt_model_l H hn
  let kN : N.Domain := ⟨K,EH _ kE⟩
  let sN : N.Domain := ⟨S,EH _ sE⟩
  let τN : N.Domain := ⟨τ,EH _ τE⟩
  let ρ : Env N 3 := ⟨fun i=>[kN,sN,τN].get i,fun _=>kN⟩
  let φ : UnarySchema 3 := {code := closedₛ .existsE (.existsE (.existsE
    (zhu_bound_val_frame_m (.bound 4) (.bound 5) (.bound 6) (.bound 3) (.bound 2) (.bound 1) .newest)))}
  have read y : φ.denote ρ y↔∃ r b f : N.Domain,
      ZhuBoundValFrame K S τ y.val r.val b.val f.val := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff]
    refine exists_congr fun r=>exists_congr fun b=>exists_congr fun f=>?_ 
    rw [rt_model_delta_l (ZF.h_transitive_l I Z hH) hn (zhu_bound_val_frame_delta ..)]
    exact zhu_bound_val_frame_read Z.1 ..

  obtain ⟨z,zE,hz⟩ := wit 2 φ ρ (Fin.cases kE (Fin.cases sE (Fin.cases τE (fun i=>Fin.elim0 i))))
    ⟨⟨y,yH⟩,(read _).mpr ⟨⟨R,rH⟩,⟨B,bH⟩,⟨F,fH⟩,τS,ebd,ev,ty⟩⟩
  obtain ⟨r,b,f,ts,er,ev',tz⟩ := (read z).mp hz
  exact (zhu_named_value_unique CM ⟨ts,r.val,b.val,f.val,zhu_bound_edges_iff.mp er,ev',tz⟩ ⟨τS,R,B,F,ed,ev,ty⟩) ▸ zE

#print axioms zhu_named_value_unique
#print axioms zhu_eval_named_value
end UltimateL.RouteCol
