import UltimateL_WoodinGHMartinSourceLex
import UltimateL_WoodinGHMartinDiagonal

/-! Turn adjacent source-norm decreases into a genuine point in the
positive ordinary projection. The triangle uses actual replacement
rows and the eventual values recover the leftmost source path digits. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate MSSourceTriangleRow / msSourceTriangleRow_m (n S δ N A) in M using Z :=
  ⟪Fn0_d(n,δ,S) ∧ ∀ i ∈ n, ∀ c,
    rd_entry0_sat_l(i,c,S) ↔ ∃ V y, rd_entry0_sat_l(i,V,N) ∧
      rd_entry0_sat_l(n,y,A) ∧ rd_entry0_sat_l(y,c,V)⟫

set_option maxHeartbeats 1900000 in
theorem gh_ms_source_limit_of_descending {w E P W δ J₀ Y N G H x A : M.Domain}
    (hw : M.IsOmega w) (source : GhMSOriginalSource Z w E P W δ J₀ Y N G H)
    (xf : Fn0_d w w x) (af : Fn0_d w E A)
    (converges : ∀ i p, Rd_entry_d i p x → ∃ k, M.mem k w ∧
      ∀ n, M.mem n w → M.MemberSubset k n → ∀ y, Rd_entry_d n y A →
        Rd_entry_d i p y)
    (decreases : ∀ n m V y z a b, M.mem n w → M.mem m w → M.SuccessorOf m n →
      Rd_entry_d n V N → Rd_entry_d n y A → Rd_entry_d m z A →
      Rd_entry_d y a V → Rd_entry_d z b V → b = a ∨ M.mem b a) :
    M.mem x E := by
  let ow := hw.isOrdinal K
  obtain ⟨D,ds⟩ := ZF.fseq_space_exists_l J Z hw δ
  have value {d V y : M.Domain} (dv : Rd_entry_d d V N) (ye : M.mem y E) :
      ∃ a, M.mem a δ ∧ Rd_entry_d y a V :=
    ((source.space V).mp (source.table.output_mem_of_pairMember dv)).2.2 y ye
  obtainₛ F,ff,raw := ⟪n ∈ w ↦ S ∈ D | S ∈ D ∧ MSSourceTriangleRow(n,S,δ,N,A)⟫ using J
  case total =>
    intro n nw
    obtain ⟨y,ye,ny⟩ := af.2.1 n nw
    have sub := ow.transitive.memberSubset nw
    obtainₛ (point) S,sf,sr := ⟪i ∈ n ↦ c ∈ δ | ∃ V, rd_entry0_sat_l(i,V,N) ∧ rd_entry0_sat_l(y,c,V)⟫ using J
    case value =>
      intro i im
      obtain ⟨V,_,iv⟩ := source.table.2.2 i (sub i im)
      obtain ⟨c,cδ,yc⟩ := value iv ye
      refine ⟨c,cδ,⟨V,iv,yc⟩,?_⟩
      rintro d ⟨U,iu,yd⟩
      have eq := source.table.1.2 _ _ _ iu iv
      exact ((source.space V).mp (source.table.output_mem_of_pairMember iv)).1.2 _ _ _ yc (eq ▸ yd)
    have sd := (ds S).mpr ⟨n,nw,sf⟩
    refine ⟨S,sd,fn0_of_function_l K sf,?_⟩
    intro i im c
    refine (sr i c).trans ⟨?_,?_⟩
    · rintro ⟨_,V,iv,yc⟩
      exact ⟨V,y,iv,ny,yc⟩
    · rintro ⟨V,z,iv,nz,zc⟩
      obtain rfl := (fn0_function_l K af).1.2 _ _ _ nz ny
      exact ⟨im,V,iv,zc⟩
  case unique =>
    intro n _ S T hs ht
    exact (fn0_function_l K hs.2.1).1.1.eq_of_pairMember_iff Z.1
      (fn0_function_l K ht.2.1).1.1 (fun i c => by
        by_cases im : M.mem i n
        · exact (hs.2.2 i im c).trans (ht.2.2 i im c).symm
        · exact ⟨fun p => (im (hs.2.1.bound_l p).1).elim,
            fun p => (im (ht.2.1.bound_l p).1).elim⟩)
  have rd {n S : M.Domain} (ns : Rd_entry_d n S F) :
      MSSourceTriangleRow (M:=M) n S δ N A := ((raw n S).mp ns).2.2
  have fall : GhMSTriangle (M:=M) F := by
    intro n m S T i a b sm ns mt im ia ib
    obtain ⟨V,y,iv,ny,ya⟩ := ((rd ns).2 i im a).mp ia
    have inn := (sm i).mpr (.inl im)
    obtain ⟨V',z,iv',mz,zb⟩ := ((rd mt).2 i inn b).mp ib
    obtain rfl := source.table.1.2 _ _ _ iv' iv
    have nw := ff.input_mem_of_pairMember ns
    have mw := ff.input_mem_of_pairMember mt
    obtain ⟨U,_,nu⟩ := source.table.2.2 n nw
    obtain ⟨c,_,zc⟩ := value nu (af.bound_l mz).2
    obtain ⟨d,_,yd⟩ := value nu (af.bound_l ny).2
    have q := gh_ms_original_source_compare Z hw source
      ((ow.mem nw).transitive.memberSubset im) iv nu zb ya zc yd
      (decreases n m U y z d c nw mw sm nu ny mz yd zc)
    rcases q with rfl | ba
    · exact fun _ => id
    · exact (source.ordinal.mem ((rd ns).1.bound_l ia).2).transitive.memberSubset ba
  obtain ⟨h,hf,stable⟩ := gh_martin_triangle_stabilizes Z hw source.ordinal
    (fn0_of_function_l K ff) (fun _ _ ns => (rd ns).1) fall
  apply source.limit x A xf af
  intro i iw
  obtain ⟨p,_,ip⟩ := xf.2.1 i iw
  obtain ⟨k,kw,conv⟩ := converges i p ip
  obtain ⟨j,sj,jw⟩ := hw.1.2 i iw
  obtain ⟨j',sj',j'w⟩ := hw.1.2 j jw
  obtain ⟨l,lw,_,st⟩ := stable j' j'w
  let cut := fun x y : M.Domain => M.MemberSubset x y
  obtain ⟨m,mw,km,lm⟩ : ∃ m, M.mem m w ∧ cut k m ∧ cut l m := by
    rcases ow.compare_eq_l Z.1 kw lw with rfl | kl | lk
    · exact ⟨k,kw,fun _ => id,fun _ => id⟩
    · exact ⟨l,lw,(ow.mem lw).transitive.memberSubset kl,fun _ => id⟩
    · exact ⟨k,kw,fun _ => id,(ow.mem kw).transitive.memberSubset lk⟩
  obtain ⟨a,_,ja⟩ := hf.2.1 j jw
  have jr : M.mem j j' := sj'.predecessor_mem
  obtain ⟨V,_,jv⟩ := source.table.2.2 j jw
  obtain ⟨S,_,ms⟩ := ff.2.2 m mw
  have jas := st m mw lm S ms j jr a ja
  obtain ⟨V',y,jv',my,ya⟩ := ((rd ms).2 j ((rd ms).1.bound_l jas).1 a).mp jas
  have hv : V' = V := source.table.1.2 _ _ _ jv' jv
  obtain ⟨g,u,yg,_,ur,ua⟩ := ((source.read j V y a jv).mp (hv ▸ ya)).2
  have ij : M.mem i j := sj.predecessor_mem
  obtain ⟨b,bP,ib⟩ := (source.paths y g yg).2.1 i iw
  refine ⟨p,b,m,ip,bP,mw,?_⟩
  intro n nw mn z nz
  obtain ⟨T,_,nt⟩ := ff.2.2 n nw
  have jat := st n nw (fun d d_l => mn d (lm d d_l)) T nt j jr a ja
  obtain ⟨U,z',ju,nz',za⟩ := ((rd nt).2 j ((rd nt).1.bound_l jat).1 a).mp jat
  have hu : U = V := source.table.1.2 _ _ _ ju jv
  have hz : z' = z := (fn0_function_l K af).1.2 _ _ _ nz' nz
  have za' : Rd_entry_d z a V := hz ▸ hu ▸ za
  obtain ⟨h',v,zh,_,vr,va⟩ := ((source.read j V z a jv).mp za').2
  have eq : u = v := source.code.1.2 _ _ _ ua va
  refine ⟨h',zh,conv n nw (fun d d_k => mn d (km d d_k)) z nz,?_⟩
  have ub : Rd_entry_d i b u := (ur.2 i b).mpr ⟨ij,ib⟩
  exact ((vr.2 i b).mp (eq ▸ ub)).2

#print axioms gh_ms_source_limit_of_descending
end UltimateL.Intro.RankMarker
