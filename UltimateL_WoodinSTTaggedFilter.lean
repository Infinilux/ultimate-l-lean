import UltimateL_WoodinSTTaggedRead

/-! Realization in each summand is equivalent to realization in
the joined code through that summand, on arbitrary restricted ranges.
The argument uses directedness to confine a filter to a single tag. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ D H C A f P L B τ E₀ E σ X G Y F Q W J₀ t a b d e j U : M.Domain}

variable (cat : GhSTCatalogue Z w R θ D C E) (sum : GhSTSum Z w D C Q W J₀ t)
    (part : GhSTComponent (M:=M) C A f P L B τ E₀)

variable (slice : GhSTSlice (M:=M) A f X Y)
include cat sum part slice

theorem gh_st_part_restrict (filter : GhLarsonFilterOn Q W J₀ X G)
    (ad : Rd_entry_d a d f) (dg : M.mem d G) :
    ∃ F, GhLarsonFilterOn P L B Y F ∧ GhSTTracks (M:=M) f F G := by
  have emb := cat.emb part
  have confined := gh_st_part_confined Z cat sum part filter ad dg
  obtainₛ F,cut := ⟪a ∈ P | ∃ d ∈ G, rd_entry0_sat_l(a,d,f)⟫
  have read c e (ce : Rd_entry_d c e f) : M.mem c F ↔ M.mem e G := by
    constructor
    · intro cf
      obtain ⟨_,e',eg,ce'⟩ := (cut c).mp cf
      exact emb.1.1.2 c e' e ce' ce ▸ eg
    exact fun eg => (cut c).mpr ⟨(gh_st_part_condition Z cat sum part ce).mp (filter.1 e eg),e,eg,ce⟩
  refine ⟨F,⟨fun c cf => ((cut c).mp cf).1,?_,⟨a,(read a d ad).mpr dg⟩,?_,?_,?_⟩,?_⟩
  · intro c cf
    obtain ⟨_,e,eg,ce⟩ := (cut c).mp cf
    exact (slice c).mpr ⟨emb.1.input_mem_of_pairMember ce,e,filter.2.1 e eg,ce⟩
  · intro c cf b bp by' cb
    obtain ⟨cp,e,eg,ce⟩ := (cut c).mp cf
    obtain ⟨_,k,kx,bk⟩ := (slice b).mp by'
    have ek := (sum.order e k).mpr ⟨A,f,P,L,B,τ,E₀,part,c,cp,b,bp,ce,bk,cb⟩
    exact (read b k bk).mpr (filter.2.2.2.1 e eg k
      ((gh_st_part_condition Z cat sum part bk).mpr bp) kx ek)
  · intro c cf b bf
    obtain ⟨_,e,eg,ce⟩ := (cut c).mp cf
    obtain ⟨_,k,kg,bk⟩ := (cut b).mp bf
    obtain ⟨r,rg,re,rk⟩ := filter.2.2.2.2.1 e eg k kg
    obtain ⟨q,_,qr,qc⟩ := gh_st_part_down Z cat sum part ce re
    obtain ⟨q',_,qr',qb⟩ := gh_st_part_down Z cat sum part bk rk
    obtain rfl := emb.2 q q' r qr qr'
    exact ⟨q,(read q r qr).mpr rg,qc,qb⟩
  · intro b by' V bv
    obtain ⟨_,j,jx,bj⟩ := (slice b).mp by'
    obtain ⟨U,ju⟩ := (sum.total j).mp (emb.1.output_mem_of_pairMember bj)
    obtain ⟨e,eg,eu⟩ := filter.2.2.2.2.2 j jx U ju
    obtain ⟨c,cp,ce⟩ := confined e eg
    exact ⟨c,(read c e ce).mpr eg,(gh_st_part_test Z cat sum part ce cp ju).mp eu b V bj bv⟩
  intro e
  constructor
  · intro eg
    obtain ⟨c,_,ce⟩ := confined e eg
    exact ⟨c,(read c e ce).mpr eg,ce⟩
  rintro ⟨c,cf,ce⟩
  exact (read c e ce).mp cf

theorem gh_st_part_extend (filter : GhLarsonFilterOn P L B Y F) :
    ∃ G, GhLarsonFilterOn Q W J₀ X G ∧ GhSTTracks (M:=M) f F G := by
  have emb := cat.emb part
  have image c (cf : M.mem c F) := (slice c).mp (filter.2.1 c cf)
  obtainₛ G,cut := ⟪d ∈ X | ∃ a ∈ F, rd_entry0_sat_l(a,d,f)⟫
  have tracks : GhSTTracks (M:=M) f F G := by
    intro d
    refine ⟨fun dg => ((cut d).mp dg).2,?_⟩
    rintro ⟨a,af,ad⟩
    obtain ⟨_,e,ex,ae⟩ := image a af
    exact (cut d).mpr ⟨emb.1.1.2 a e d ae ad ▸ ex,a,af,ad⟩
  obtain ⟨a,af⟩ := filter.2.2.1
  obtain ⟨_,d,_,ad⟩ := image a af
  refine ⟨G,⟨?_,fun e eg => ((cut e).mp eg).1,⟨d,(tracks d).mpr ⟨a,af,ad⟩⟩,?_,?_,?_⟩,tracks⟩
  · intro e eg
    obtain ⟨c,cf,ce⟩ := (tracks e).mp eg
    exact (gh_st_part_condition Z cat sum part ce).mpr (filter.1 c cf)
  · intro e eg k _ kx ek
    obtain ⟨c,cf,ce⟩ := (tracks e).mp eg
    obtain ⟨b,bp,bk,cb⟩ := gh_st_part_up Z cat sum part ce ek
    have by' := (slice b).mpr ⟨emb.1.input_mem_of_pairMember bk,k,kx,bk⟩
    exact (tracks k).mpr ⟨b,filter.2.2.2.1 c cf b bp by' cb,bk⟩
  · intro e eg k kg
    obtain ⟨c,cf,ce⟩ := (tracks e).mp eg
    obtain ⟨b,bf,bk⟩ := (tracks k).mp kg
    obtain ⟨q,qf,qc,qb⟩ := filter.2.2.2.2.1 c cf b bf
    obtain ⟨_,r,_,qr⟩ := image q qf
    exact ⟨r,(tracks r).mpr ⟨q,qf,qr⟩,(sum.order r e).mpr
      ⟨A,f,P,L,B,τ,E₀,part,q,filter.1 q qf,c,filter.1 c cf,qr,ce,qc⟩,
      (sum.order r k).mpr ⟨A,f,P,L,B,τ,E₀,part,q,filter.1 q qf,b,filter.1 b bf,qr,bk,qb⟩⟩
  intro j jx U ju
  by_cases localRow : ∃ b V, Rd_entry_d b j f ∧ Rd_entry_d b V B
  · obtain ⟨b,V,bj,bv⟩ := localRow
    have by' := (slice b).mpr ⟨emb.1.input_mem_of_pairMember bj,j,jx,bj⟩
    obtain ⟨c,cf,cv⟩ := filter.2.2.2.2.2 b by' V bv
    obtain ⟨_,e,_,ce⟩ := image c cf
    refine ⟨e,(tracks e).mpr ⟨c,cf,ce⟩,(gh_st_part_test Z cat sum part ce (filter.1 c cf) ju).mpr ?_⟩
    intro b' V' bj' bv'
    obtain rfl := emb.2 b b' j bj bj'
    obtain ⟨_,_,_,_,_,code⟩ := cat.localCode part
    exact code.denseRows.2 b V V' bv bv' ▸ cv
  exact ⟨d,(tracks d).mpr ⟨a,af,ad⟩,(gh_st_part_test Z cat sum part ad (filter.1 a af) ju).mpr
    (fun b V bj bv => (localRow ⟨b,V,bj,bv⟩).elim)⟩

#print axioms gh_st_part_restrict
#print axioms gh_st_part_extend
end UltimateL.Intro.RankMarker
